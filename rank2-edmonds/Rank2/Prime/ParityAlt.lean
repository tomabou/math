import Rank2.Stack
import Rank2.Schur
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Alternating forms in all characteristics. The quadratic identity is needed
in characteristic two, where the signed transpose test alone does not suffice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I J B D T R K : Type} [Field K]
    {H : Matrix T T K} {X : Matrix B B K} {U : Matrix B T K}
    [Fintype T] [Fintype B]

def Alt (H : Matrix T T K) := ∀ v : T → K, v ⬝ᵥ (H *ᵥ v) = 0

omit [Fintype B] in
theorem Alt.cross (h : Alt H) (v w : T → K) : v ⬝ᵥ (H *ᵥ w) = -(w ⬝ᵥ (H *ᵥ v)) := by
  have e := h (v+w)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,zero_add,add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

omit [Fintype B] in
theorem Alt.zero (h : Alt H) (i : T) : H i i = 0 := by
  classical
  simpa [Matrix.mulVec_single,Matrix.col_apply] using h (Pi.single i 1)

omit [Fintype B] in
theorem Alt.flip (h : Alt H) (i j : T) : H i j = -H j i := by
  classical
  simpa [Matrix.mulVec_single,Matrix.col_apply] using h.cross (Pi.single i 1) (Pi.single j 1)

omit [Fintype B] in
theorem Alt.transpose (h : Alt H) : Hᵀ = -H := by
  ext i j
  exact h.flip j i

omit [Fintype B] in
theorem Alt.inverse [DecidableEq T] (h : Alt H) (hu : H.det ≠ 0) : Alt H⁻¹ := by
  intro v
  have he := h (H⁻¹ *ᵥ v)
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),one_mulVec,
    dotProduct_comm] at he
  exact he

theorem Alt.congr (h : Alt X) (U : Matrix B T K) : Alt (Uᵀ * X * U) := by
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact h _

theorem dot_pair (v : B ⊕ T → K) (x : B → K) (y : T → K) :
    v ⬝ᵥ Sum.elim x y = v ∘ Sum.inl ⬝ᵥ x + v ∘ Sum.inr ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type]

theorem Alt.augment (h : Alt X) (h' : Alt H) (U : Matrix B T K) :
    Alt (fromBlocks X U (-Uᵀ) H) := by
  intro v
  rw [fromBlocks_mulVec,dot_pair,dotProduct_add,dotProduct_add,
    h,h',zero_add,add_zero,neg_mulVec,dotProduct_neg,dotProduct_mulVec,
    mulVec_transpose,dotProduct_comm (v ∘ Sum.inr),add_neg_cancel]

end Rank2.Parity

