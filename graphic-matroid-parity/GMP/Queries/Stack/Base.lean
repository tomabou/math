import GMP.Queries.Pool.Buffered
import GMP.Queries.Bridge.Seek

/-!
# Interfaces for the nested time intervals

A state has a local pool and a private part. The pool lists
exactly its current input, even if the private part is idle.
The environment is shared and is passed explicitly to all
operations. The cost of a transition consists of a fixed charge
and a charge per current input occurrence. The number of unused
pool addresses does not enter this expression.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Keys (Bit)

abbrev Cell (X S : Type) := Pool.Data X × S
abbrev Cache (X S : Type) := Account (Row X) S
abbrev Move (S Z : Type) := S × Z → Run (S × Z)
abbrev Action (X S Z : Type) := Handler (Row X) (S × Z)

structure Fee where
  fixed : ℕ
  each : ℕ

def Fee.eval (b : Fee) (n : ℕ) := b.fixed+n*b.each
def Fee.add (b c : Fee) : Fee := ⟨b.fixed+c.fixed,b.each+c.each⟩

theorem Fee.eval_add (b c : Fee) (n : ℕ) : (b.add c).eval n = b.eval n+c.eval n := by
  simp only [Fee.eval,Fee.add,Nat.mul_add]
  omega

variable {X S T Z Y : Type} {M k c : ℕ} {z z' : Z} {P : X → Prop}
  {R Q : Cache X S} {r : S → Prop} {p : Move S Z} {f : Fee}

def held (z : Z) (R : Cache X S) : Cache X (S × Z) :=
  fun s x k => s.2 = z ∧ R s.1 x k

def idle (r : S → Prop) : Cache X S := fun s _ _ => r s

def On (P : X → Prop) (x : Multiset (Row X)) := ∀ i ∈ x.map Prod.snd, P i

def Transition (p : Move S Z) (M : ℕ) (z z' : Z) (P : X → Prop)
    (R Q : Cache X S) (f : Fee) :=
  ∀ s x k, R s x k → Legal M x → On P x →
    let y := p (s,z)
    y.1.2 = z' ∧ ∃ i, Q y.1.1 x i ∧ y.2+i ≤ f.eval x.card+k

def Responsive (p : Net.Machine S Z X Y) (M : ℕ) (z : Z) (P : X → Prop)
    (R : Cache X S) (y : Y) (v : X → Bit) (c : ℕ) :=
  ∀ s x k, R s x k → Legal M x → On P x → Bridge.Solves p s z y x v c

theorem Transition.weaken (a : Transition p M z z' P R Q f) {g : Fee}
    (le : ∀ n, f.eval n ≤ g.eval n) : Transition p M z z' P R Q g := by
  intro s x k start ok active
  obtain ⟨e,i,n,h⟩ := a s x k start ok active
  exact ⟨e,i,n,h.trans (Nat.add_le_add_right (le _) _)⟩

theorem Transition.restrict (a : Transition p M z z' P R Q f) {L : X → Prop}
    (sub : ∀ x, L x → P x) : Transition p M z z' L R Q f :=
  fun s x k start ok active => a s x k start ok (fun i hi => sub _ (active i hi))

structure Device (X S Z Y : Type) where
  reserve : ℕ × Z → Run (S × Z)
  wake : Move (Cell X S) Z
  retire : Move (Cell X S) Z
  update : Action X (Cell X S) Z
  ask : Net.Machine (Cell X S) Z X Y
  advance : Move (Cell X S) Z

structure CheckedDevice (d : Device X S Z Y) : Prop where
  reserve : Checked Bit d.reserve
  wake : Checked Bit d.wake
  retire : Checked Bit d.retire
  update : Checked Bit d.update
  ask : Checked Bit d.ask
  advance : Checked Bit d.advance

def Prepared (p : ℕ × Z → Run (S × Z)) (M : ℕ) (z : Z) (r : S → Prop) (c : ℕ) :=
  (p (M,z)).1.2 = z ∧ r (p (M,z)).1.1 ∧ (p (M,z)).2 ≤ c

end GMP.Queries.Stack
