import Rank2.Forest.PrimalOverhead

/-! Absorb the logarithmic simulation overhead simultaneously for
the two independent dimension parameters. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Extension Assembly

variable {n p m c w : ℕ} {δ : ℝ}

def bound (c D : ℕ) (L A : ℝ) :=
  (160+20*(c:ℝ))*L + ((18*(D:ℝ)+6)*L)*A

theorem install_budget (full : Bool) {L A : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hA : 0 < A)
    (hl : ∀ t : ℕ, (logarithm (capacity c t):ℝ)^3 ≤ L*(width t:ℝ)^δ)
    (hn : 0 < n)
    (hw : (w:ℝ) ≤ A*((extent n p m:ℝ)^(9/4+δ)+(width m:ℝ)^(exponent full δ))) (D : ℕ) :
    (installW D (capacity c m) n p m w:ℝ) ≤
      bound c D L A * ((extent n p m:ℝ)^(9/4+(δ+δ)) + (width m:ℝ)^(exponent full (δ+δ))) := by
  have h₀ := (Nat.cast_le (α := ℝ)).mpr (setup_le (p := p) (m := m) (c := c) (D := D)
    (w := w) hn)
  rw [Nat.cast_add,Nat.cast_mul] at h₀
  have hf := (Nat.cast_le (α := ℝ)).mpr (factor_width D (capacity c m))
  push_cast at hf
  have hm := hf.trans (mul_le_mul_of_nonneg_left (hl m) (by positivity))
  have he : (width m:ℝ) ≤ extent n p m := by
    exact_mod_cast (show width m ≤ extent n p m by unfold width extent;omega)
  have hN := hm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) he hδ.le) hL.le) (by positivity))
  apply h₀.trans
  rw [bound,add_mul]
  refine add_le_add ((overhead_budget hδ hL hl n p m).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))) ?_
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
  rw [mul_add A,mul_add]
  have h₁ := mul_le_mul_of_nonneg_right hN
    (show 0 ≤ A*(extent n p m:ℝ)^(9/4+δ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ A*(width m:ℝ)^(exponent full δ) by positivity)
  have h₃ := width_one m
  rw [show 9/4+(δ+δ) = 9/4+δ+δ by ring,show exponent full (δ+δ) = exponent full δ+δ by unfold exponent;ring,
    Real.rpow_add (show 0 < (extent n p m:ℝ) by linarith) (9/4+δ) δ,
    Real.rpow_add (show 0 < (width m:ℝ) by linarith) (exponent full δ) δ]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Rank2.Primal

