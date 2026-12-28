import GMP.Panels.Inspect

/-!
# Local search obligations for short lengths

A numerical reply is required only on a branch where the algorithm
uses it. In particular no coefficient of a high exit at the banned
color is ever requested.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S : Type} {n : ℕ} {B : Board (Fin n)}
  (M : Account S) (L : Guide B) (u : Front (Fin n)) (i j : Fin n)
  (w : ℕ) (q : Directory S) (H : Tools S)

/-- One nonzero entry of the second column, used without a ban.
Unary tests use the same key in both slots. -/
def Light (B : Board (Fin n)) (code : ℕ) : Prop :=
  ∀ s, M.valid s →
    let z := q.seek.run (s,keys B i j,code,free)
    Charge M s z w ∧ Located u (B.A j) z.1.2

/-- A single contact with a possible excluded color. -/
def Once (selector : ℕ) : Prop :=
  ∀ s, M.valid s → ∀ ban,
    let z := H.cross.run (s,keys B i j,selector,ban)
    Charge M s z w ∧ Single L u (M.pending z.1.1) i j selector ban z.1.2.1

structure Both : Prop where
  ordinary : ∀ a, B.A i a ≠ 0 → L.ordinary a
  left : Once M L u i j w H 0
  right : Once M L u i j w H 1
  combine : ∀ s, M.valid s →
    let z := H.cross.run (s,keys B i j,2,free)
    Charge M s z w ∧ SumTest L u (M.pending z.1.1) i j z.1.2

structure PairPrivate : Prop where
  left : Light M u j i w q B 3
  right : Light M u i j w q B 3
  savedL : ∃ D, u.On (B.A i) D
  savedR : ∃ D, u.On (B.A j) D

structure Masked : Prop where
  force : B.forced i j
  check : ∀ t a, Witness u (B.A j) t a → ∀ s, M.valid s →
    let z := H.cross.run (s,keys B i j,4,exclude t)
    Charge M s z w ∧ Covered L u (M.pending z.1.1) i j a z.1.2.1

/-- High and single columns adjoining a private entrance. -/
structure Mixed (flag : Bool) : Prop where
  right : Light M u i j w q B 3
  saved : ∃ D, u.On (B.A j) D
  above : flag = true → Masked M L u i j w H
  ordinary : flag = false → Once M L u i j w H 0

/-- Exact kind tags and the necessary access for each branch. -/
inductive Shape : ℕ × ℕ → Prop where
  | one (same : i = j) (test : Once M L u i i w H 0) : Shape (0,0)
  | hidden (same : i = j) (test : Light M u i i w q B 3) : Shape (1,1)
  | regular (req : u.Request i j) (test : Both M L u i j w H) : Shape (0,0)
  | privatePair (req : u.Request i j) (test : PairPrivate M (B := B) u i j w q) :
      Shape (1,1)
  | forward (flag : Bool) (req : u.Request i j) (test : Mixed M L u i j w q H flag) :
      Shape ((if flag then 2 else 0),1)
  | backward (flag : Bool) (req : u.Request i j) (test : Mixed M L u j i w q H flag) :
      Shape (1,(if flag then 2 else 0))

end GMP.Panels.Short
