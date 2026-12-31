import Rank2.Prime.ParityPairs

/-! An implicit alternating matrix witnesses every reduced panel. Its new entries
are unaltered old entries, scaled input columns and signed constants. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Elim Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}
    [Fintype I] [Fintype B] [DecidableEq B]
    {T : Type} {V : Matrix B T K}

def probe (X : Matrix B B K) (U : Matrix B T K) := Uᵀ * X⁻¹ * U

omit [DecidableEq I] [Fintype I] in
theorem probe_alt [Fintype T] (hx : Alt X) (hd : X.det ≠ 0) (V : Matrix B T K) :
    Alt (probe X V) := (hx.inverse hd).congr V

def augment (X : Matrix B B K) (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :=
  fromBlocks X (U * tilt s c) (-(U * tilt s c)ᵀ) (dummy s)

omit [DecidableEq B] in
theorem augment_alt (hx : Alt X) (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :
    Alt (augment X U s c) := hx.augment (dummy_alt _) _

theorem augmented_schur (X : Matrix B B K) (U : Matrix B (Pair I) K) (s : I → Bool) (c : I → K) :
    schur X (U * tilt s c) (-(U * tilt s c)ᵀ) (dummy s) = packet (probe X U) s c := by
  simp only [schur,probe,packet,Matrix.neg_mul,Matrix.transpose_mul,sub_neg_eq_add,
    Matrix.mul_assoc]

theorem augment_det (hx : X.det ≠ 0) (hd : (packet (probe X U) s c).det ≠ 0) :
    (augment X U s c).det ≠ 0 :=
  Elim.block_det hx (by rw [augmented_schur]; exact hd)

def transition (H : Panel I K) (P : Matrix (Pair I) T K) (Q : Matrix T (Pair I) K)
    (R : Matrix T T K) (s : I → Bool) (c : I → K) :=
  R - Q * tilt s c * (packet H s c)⁻¹ * ((tilt s c)ᵀ * P)

theorem transitioned (hx : X.det ≠ 0) (hd : (packet (probe X U) s c).det ≠ 0) (V : Matrix B T K) :
    probe (augment X U s c) (V.fromRows (0 : Matrix (Pair I) T K)) =
      transition (probe X U) (Uᵀ * X⁻¹ * V) (Vᵀ * X⁻¹ * U) (probe X V) s c := by
  have hh : (schur X (U * tilt s c) (-(U * tilt s c)ᵀ) (dummy s)).det ≠ 0 :=
    by rwa [augmented_schur]
  rw [transition,probe,augment,Matrix.mul_assoc,Elim.block_inverse_mul hx hh,
    Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,Matrix.transpose_zero,
    Matrix.zero_mul,add_zero,augmented_schur]
  simp only [probe,Matrix.neg_mul,Matrix.transpose_mul,zero_sub,neg_neg,Matrix.mul_assoc,
    Matrix.mul_sub]

end Rank2.Parity

