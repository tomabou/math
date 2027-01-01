import FastLDMI.Envelope.Analytic

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Full clock in terms of the public and private input dimensions -/

def budget (C ε : ℝ) (N W : ℕ) :=
  C * (N:ℝ)^(5/2+ε) * Real.log (2+(W:ℝ))

theorem total (a : Rates d M f α b e q u) (s : Profile u d r A δ)
    (gap : 2*δ < ε) (lo : N ≤ d) (hi : d ≤ 107776*N) (W : ℕ) :
    (totalBound N W d M f α b e q : ℝ) ≤ budget (constant r A δ ε) ε N W := by
  have e := (Nat.cast_le.mpr (a.total lo W) : (totalBound N W d M f α b e q : ℝ) ≤ _)
  apply (e.trans (estimate a s gap W)).trans
  have t : (d:ℝ) ≤ 107776*N := by exact_mod_cast hi
  have p := s.nonneg
  have z := Real.rpow_le_rpow (Nat.cast_nonneg _) t (show 0 ≤ 5/2+ε by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at z
  have i := prefactor_pos r s.positive gap
  have j := ratio_pos
  have y : 0 ≤ Real.log (2+(W:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) W])
  unfold budget constant
  rw [mul_assoc (_ * ratio) ((107776:ℝ)^(5/2+ε)) ((N:ℝ)^(5/2+ε))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) y

theorem dimension (pos : 0 < k) (small : k ≤ 256) (eq : d = k*dim n x y) :
    LDMI.inputSize n x y ≤ d ∧ d ≤ 107776*LDMI.inputSize n x y := by
  rw [eq]
  have h := Nat.mul_le_mul small (dim_bound n x y)
  have t := Nat.le_mul_of_pos_left (dim n x y) pos
  have u := dim_lower n x y
  rw [← Nat.mul_assoc] at h
  omega

theorem standard (a : Rates d M f α b e q u) (s : Profile u d r A δ)
    (gap : 2*δ < ε) (pos : 0 < k) (small : k ≤ 256) (eq : d = k*dim n x y) (W : ℕ) :
    (totalBound (LDMI.inputSize n x y) W d M f α b e q : ℝ) ≤
      budget (constant r A δ ε) ε (LDMI.inputSize n x y) W := by
  obtain ⟨l,h⟩ := dimension pos small eq
  exact total a s gap l h W

end
end FastLDMI.Envelope
