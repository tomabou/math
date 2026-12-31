import Rank2.Prime.ParitySlot
import Rank2.Prime.ParityAtom

/-! An independent union of pairs realizes twice its cardinality, even over the
two-element field. No generic scalar choice is needed on this support. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}
    [Fintype I] [Fintype B] [DecidableEq B]

section
variable {D T R : Type} [Fintype D] [Fintype T] {M : Matrix R D K}

omit [DecidableEq I] [Fintype I] [Fintype B] [DecidableEq B] [Fintype T] in
theorem full_column (M : Matrix R D K) : M.rank = Fintype.card D ↔ LinearIndependent K M.col := by
  rw [← Matrix.mulVec_injective_iff]
  change M.rank = _ ↔ Function.Injective (⇑M.mulVecLin)
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change Module.finrank K M.mulVecLin.range = _ ↔ _
  omega

omit [DecidableEq I] [Fintype I] [Fintype B] [DecidableEq B] in
theorem rank_inj (h : LinearIndependent K M.col) (N : Matrix D T K) :
    (M * N).rank = N.rank := by
  have hi := Matrix.mulVec_injective_iff.mpr h
  have he : (M * N).mulVecLin.ker = N.mulVecLin.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_zero M,hi.eq_iff]
  have hm := (M*N).mulVecLin.finrank_range_add_finrank_ker
  rw [he] at hm
  exact Nat.add_right_cancel (hm.trans N.mulVecLin.finrank_range_add_finrank_ker.symm)

omit [DecidableEq I] [Fintype I] [Fintype B] [DecidableEq B] [Fintype T] in
theorem square_det [DecidableEq D] (M : Matrix D D K) :
    M.det ≠ 0 ↔ M.rank = Fintype.card D := by
  rw [full_column,← Matrix.mulVec_injective_iff,Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

end

def independent (U : Matrix B (Pair I) K) (s : I → Bool) :=
  LinearIndependent K (slice U s).col

def count (s : I → Bool) := Fintype.card (Pick s)

omit [DecidableEq I] [DecidableEq B] [Fintype B] in
theorem slots_card (s : I → Bool) : Fintype.card (Pair (Pick s)) = 2 * count s := by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,count]

omit [DecidableEq I] [DecidableEq B] [Fintype B] in
theorem independent_iff : independent U s ↔ (slice U s).rank = 2 * count s := by
  rw [independent,← full_column,slots_card]

omit [DecidableEq B] in
theorem independent.rank (h : independent U s) :
    (U * skew (switch s : I → K) * Uᵀ).rank = 2 * count s := by
  rw [slice_form,Matrix.mul_assoc,rank_inj h,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr
      (skew_unit fun _ => one_ne_zero)),Matrix.rank_transpose]
  exact independent_iff.mp h

end Rank2.Parity

