import GMP.Queries.Stack.Pool
import GMP.Queries.Stack.Switch

/-!
# Guarantees of a device in one numerical state

Reserve, wake, mutate, query, retire and advance are separate
pieces of checked pseudocode. Each transition theorem is about
one of those exact pieces. The account travels with the private
part while the current input stays in the pool.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Keys (Bit)

structure Bill where
  reserve : ℕ
  wake : Fee
  retire : Fee
  update : ℕ
  ask : ℕ

structure Status (X S : Type) where
  M : ℕ
  dormant : S → Prop
  working : Cache X S
  cost : Bill

variable {X S Z Y : Type}

def Status.off (h : Status X S) := Pool.Buffered h.M (idle (X := X) h.dormant)
def Status.on (h : Status X S) := Pool.Buffered h.M h.working

structure Runs (d : Device X S Z Y) (h : Status X S) (z : Z) (P : X → Prop) : Prop where
  reserve : Prepared d.reserve h.M z h.dormant h.cost.reserve
  wake : Transition d.wake h.M z z P h.off h.on h.cost.wake
  retire : Transition d.retire h.M z z P h.on h.off h.cost.retire
  update : Funded d.update (Legal h.M) (held z h.on) h.cost.update

def Answers (d : Device X S Z Y) (h : Status X S) (z : Z) (P : X → Prop)
    (y : Y) (r : X → Bit) :=
  Responsive d.ask h.M z P h.on y r h.cost.ask

def Advances (d : Device X S Z Y) (h l : Status X S) (z z' : Z) (P : X → Prop) (f : Fee) :=
  Transition d.advance h.M z z' P h.on l.on f

variable {d : Device X S Z Y} {h l : Status X S} {z z' : Z} {P R : X → Prop}

theorem Runs.restrict (a : Runs d h z P) (sub : ∀ x, R x → P x) : Runs d h z R :=
  ⟨a.reserve,a.wake.restrict sub,a.retire.restrict sub,a.update⟩

theorem renew_spec {shift : Z → Run Z} {c : ℕ}
    (u : Runs d h z P) (v : Runs d l z' P) (m : h.M = l.M) (e : h.dormant = l.dormant)
    (move : (shift z).1 = z') (tm : (shift z).2 ≤ c) :
    Transition (renew d.retire shift d.wake) h.M z z' P h.on l.on
      (replacement h.cost.retire l.cost.wake c) := by
  apply u.retire.renew move tm
  have eq : h.off = l.off := by rw [Status.off,Status.off,m,e]
  rw [eq,m]
  exact v.wake

end GMP.Queries.Stack
