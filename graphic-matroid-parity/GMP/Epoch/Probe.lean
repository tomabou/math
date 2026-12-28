import GMP.Epoch.Stock

/-! # Reading one table while the opposite table remains in place -/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}
variable {a : Duo E} {S R : Snapshot E} {v : Values} {e : E}
  {x y : Batch 4} {U V : Menu × Menu}
  {z : a.Active} {w : a.Ready}
variable {o : Stock a x y} {t : Prompt 4} {P Q : ℕ → Prop}

def Supports (a : Runner E) (x : Batch 4) (S : Snapshot E) (U : Menu) (v : Values)
    (e : E) (t : Prompt 4) (P Q : ℕ → Prop) :=
  Question a.p.f a.p.rev x a.p.ports S U v e t.1 t.2.1 t.2.2 P ∧
  ∀ i, Near.Aggregate.goal x.s t.1 (Near.Aggregate.eligible S t.2.1.2 P) i ↔ Q i

theorem result {D : ℕ → Prop} (same : ∀ i, D i ↔ Q i)
    (ok : Near.Union.Result D j) : Near.Union.Result Q j := by
  have : D = Q := funext (fun i => propext (same i))
  rwa [← this]

namespace Duo

variable (a : Duo E)

def left (x : a.Active × Prompt 4) : Run (a.Active × ℕ) :=
  let z := frame a.l.find (x.1.1.2,x.2,x.1.1.1,x.1.2)
  ((((z.1.2.1.1,z.1.1),z.1.2.1.2),z.1.2.2),z.2)

def right (x : a.Active × Prompt 4) : Run (a.Active × ℕ) :=
  let z := frame a.r.find (x.1.1.1,x.2,x.1.1.2,x.1.2)
  ((((z.1.1,z.1.2.1.1),z.1.2.1.2),z.1.2.2),z.2)

def look (f : Bool) : a.Active × Prompt 4 → Run (a.Active × ℕ) :=
  if f then a.left else a.right

attribute [local irreducible] Runner.find

theorem look_checked (f : Bool) : Checked Bit (a.look f) := by
  cases f
  · change Checked Bit a.right
    unfold right
    certify_cost [a.r.find_checked]
  change Checked Bit a.left
  unfold left
  certify_cost [a.l.find_checked]

def Offered (x y : Batch 4) (S : Snapshot E) (U : Menu × Menu) (v : Values)
    (e : E) (f : Bool) (t : Prompt 4) (P Q : ℕ → Prop) :=
  if f then Supports a.l x S U.1 v e t P Q else Supports a.r y S U.2 v e t P Q

end Duo

end GMP.Epoch
