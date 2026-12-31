import Rank2.Prime.ParityIndependent

/-! Terminal certificate of the paired algorithm. The selected columns must be
independent because the selected packet columns have full rank. Conversely an
explicit multiplier of the augmented matrix factors through those columns,
so they span the original principal minor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}
    [Fintype I] [Fintype B] [DecidableEq B]

theorem packet_factor (X : Matrix B B K) (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :
    packet (probe X U) s c * slots s = (tilt s c)ᵀ * Uᵀ * X⁻¹ * slice U s := by
  rw [packet,Matrix.add_mul,dummy_slots,zero_add,Matrix.mul_assoc,tilt_slots,probe,slice_eq]
  simp only [Matrix.mul_assoc]

theorem packet_independent (hd : (packet (probe X U) s c).det ≠ 0) : independent U s := by
  rw [independent,← full_column]
  refine le_antisymm (Matrix.rank_le_card_width _) ?_
  calc
    _ = (1 : Panel (Pick s) K).rank := Matrix.rank_one.symm
    _ = _ := congrArg Matrix.rank (slots_ortho (K:=K) s).symm
    _ ≤ _ := Matrix.rank_mul_le_right .. 
    _ = _ := (Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hd)).symm
    _ ≤ (slice U s).rank := by rw [packet_factor]; exact Matrix.rank_mul_le_right ..

def slack (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :=
  (-dummy s) * (tilt s c)ᵀ * Uᵀ

theorem slack_factor (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :
    augment (U * skew c * Uᵀ) U s c * (1 : Matrix B B K).fromRows (slack U s c) =
      (U * skew (restricted s c)).fromRows (-1 : Panel I K) * slots s * (slice U s)ᵀ := by
  rw [augment,slack,Matrix.fromBlocks_mul_fromRows,Matrix.mul_one,Matrix.mul_one,
    slice_eq,Matrix.transpose_mul U (slots s),← Matrix.mul_assoc _ (slots s)ᵀ,
    Matrix.mul_assoc _ (slots s),slots_proj,Matrix.fromRows_mul,Matrix.mul_assoc U (skew (restricted s c)),restricted_keep,Matrix.neg_mul (1 : Panel I K),
    Matrix.one_mul,Matrix.fromRows_mul]
  congr 1
  · have h := tilt_cancel s c
    rw [Matrix.mul_assoc U (tilt s c),← Matrix.mul_assoc (tilt s c),
      ← Matrix.mul_assoc (tilt s c),h]
    simp only [Matrix.mul_assoc,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_add,Matrix.mul_neg,
      ← add_assoc,add_neg_cancel,zero_add]
    rfl
  · rw [Matrix.transpose_mul,← Matrix.mul_assoc (dummy s),← Matrix.mul_assoc (dummy s),
      dummy_square,Matrix.sub_mul,Matrix.one_mul,active_tilt,Matrix.sub_mul,Matrix.neg_mul]
    abel

theorem packet_spanning (hx : (U * skew c * Uᵀ).det ≠ 0)
    (hd : (packet (probe (U * skew c * Uᵀ) U) s c).det ≠ 0) :
    Fintype.card B ≤ (slice U s).rank := by
  have he := augment_det hx hd
  let W := (1 : Matrix B B K).fromRows (slack U s c)
  calc
    _ = (1 : Matrix B B K).rank := Matrix.rank_one.symm
    _ = (W.submatrix Sum.inl id).rank := rfl
    _ ≤ W.rank := Matrix.rank_submatrix_le ..
    _ = _ := (Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr he)).symm
    _ ≤ (slice U s).rank := by
      unfold W
      rw [slack_factor]
      exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_transpose _).le

theorem terminal (hx : (U * skew c * Uᵀ).det ≠ 0)
    (hd : (packet (probe (U * skew c * Uᵀ) U) s c).det ≠ 0) :
    independent U s ∧ 2 * count s = Fintype.card B ∧
      (U * skew (switch s : I → K) * Uᵀ).det ≠ 0 := by
  have hi := packet_independent hd
  have he := (independent_iff.mp hi).symm.trans
    (le_antisymm (Matrix.rank_le_card_height _) (packet_spanning hx hd))
  exact ⟨hi,he,(square_det _).mpr (hi.rank.trans he)⟩

end Rank2.Parity

