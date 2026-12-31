import NR53.Legs

/-! At the entrance to W.5 the strong dictionary has no positive branch.
Row and column prices are in doubled units throughout this module. -/
set_option autoImplicit false
namespace NR53
open Finset Matrix
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {D : Prices r e} {w : Fin p → ℤ} {q : Fin p → Fin r}

def ActiveRow (A : Mat F r p) (i : Fin p) (x : Fin r) : Prop :=
  A x (i,false) ≠ 0 ∨ A x (i,true) ≠ 0

def Leader (A : Mat F r p) (D : Prices r e) (q : Fin p → Fin r) :=
  ∀ i x, ActiveRow A i x → ActiveRow A i (q i) ∧ D.price x ≤ D.price (q i)

structure Axial (A : Mat F r p) (w : Fin p → ℤ) (B : Mat F r p)
    (a : Fin r → ℤ) (b : Fin p × Bool → ℤ) : Prop where
  plane : ∀ i, plane B i = plane A i
  sum : ∀ i, b (i,false) + b (i,true) = 2*w i
  contact : ∀ x j, B x j ≠ 0 → 0 ≤ a x + b j

namespace Legs

def rowPrice (D : Prices r e) (x : Fin r) := -(2*D.price x)

def price (D : Prices r e) (w : Fin p → ℤ) (q : Fin p → Fin r)
    (j : Fin p × Bool) : ℤ :=
  if j.2 then 2*w j.1 - 2*D.price (q j.1) else 2*D.price (q j.1)

theorem entry (h : Weak A w D) (l : Leader A D q) :
    Axial A w (table A q) (rowPrice D) (price D w q) where
  plane := plane_eq _ _
  sum i := by simp [price]
  contact x j nz := by
    rcases j with ⟨i,k⟩
    change change (A (q i) (i,false)) (A (q i) (i,true))
      (A x (i,false)) (A x (i,true)) k ≠ 0 at nz
    obtain ⟨v,le⟩ := l i x (supported nz)
    cases k
    · simp only [rowPrice,price,Bool.false_eq_true,ite_false]
      omega
    · have t := h.localBound i (q i) x (two v nz)
      have g : 0 ≤ D.dist (q i) x := D.nonneg _ _
      simp only [rowPrice,price,ite_true]
      omega

end Legs

end NR53
