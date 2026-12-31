import NR53.Triangular

/-! Preservation of weak minor constraints and behavior of the
equal-price blocks under a supported row transformation. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {D : Prices r e}
  {R M : Matrix (Fin r) (Fin r) F} {w : Fin p → ℤ}

theorem minor_product (R : Matrix (Fin r) (Fin r) F) (A : Mat F r p)
    (i : Fin p) (x y : Fin r) :
    minor2 (R*A) i x y = ∑ a, ∑ b, R x a * R y b * minor2 A i a b := by
  simp only [minor2,Matrix.mul_apply,sum_mul,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem Weak.transform (h : Weak A w D) (t : D.Tri R) : Weak (R*A) w D := by
  refine ⟨h.odd,?_⟩
  intro i x y nz
  rw [minor_product] at nz
  obtain ⟨a,_,m⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨b,_,n⟩ := exists_ne_zero_of_sum_ne_zero m
  obtain ⟨u,z⟩ := mul_ne_zero_iff.mp n
  obtain ⟨l,k⟩ := mul_ne_zero_iff.mp u
  have left := t x a l
  have right := t y b k
  have eq := h.localBound _ _ _ z
  have e := D.dist_triangle x a y
  have f := D.dist_triangle a b y
  rw [D.dist_comm b y] at f
  unfold Prices.before at left right
  omega

namespace Prices
variable {z : Fin r} {c : Fin r → F}

def supports (D : Prices r e) (z : Fin r) (c : Fin r → F) :=
  ∀ x, c x ≠ 0 → D.price x + D.price z + D.dist x z ≤ 0

def contact (D : Prices r e) (z : Fin r) (c : Fin r → F) :=
  fun x => if D.price x + D.price z = 0 then c x else 0

theorem branch_sum (q : Prop) [Decidable q] (f : Fin r → F) :
    (if q then ∑ i, f i else 0) = ∑ i, if q then f i else 0 := by
  by_cases t : q <;> simp [t]

theorem supports.filter (a : D.supports z c) (t : D.Tri R) :
    D.contact z (R *ᵥ c) = D.diagPart R *ᵥ D.contact z c := by
  funext x
  simp only [contact,mulVec,dotProduct,diagPart,of_apply,branch_sum]
  apply sum_congr rfl
  intro y _
  by_cases u : R x y = 0
  · simp [u]
  by_cases v : c y = 0
  · simp [v]
  have b := (t _ _ u).le
  have d := a _ v
  have n : 0 ≤ D.dist y z := D.nonneg _ _
  split_ifs <;> first | omega | simp

theorem Tri.diag_mul (a : D.Tri M) (b : D.Tri R) :
    D.diagPart (M*R) = D.diagPart M * D.diagPart R := by
  ext x y
  simp only [diagPart,of_apply,Matrix.mul_apply,branch_sum]
  apply sum_congr rfl
  intro z _
  by_cases u : M x z = 0
  · simp [u]
  by_cases v : R z y = 0
  · simp [v]
  have := (a _ _ u).le
  have := (b _ _ v).le
  split_ifs <;> first | omega | simp

end Prices
end NR53
