import Rank2.BudgetInt.Config

/-! Two-sided bounds for the integer work budget. The same rational
slack works for the preprocessing and both variable-count exponents. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {n p m r s : ℕ}

open Assembly
namespace BudgetInt

variable {A : Config} {ε D : ℝ}

structure Window (A : Config) (ε : ℝ) : Prop where
  pos : 0 < A.denominator
  lower : ε/2 ≤ (A.numerator:ℝ)/A.denominator
  upper : (A.numerator:ℝ)/A.denominator ≤ ε

theorem Window.term (h : Window A ε) (i j : ℕ) (hj : 0 < j)
    (hi : (i:ℝ)/j ≤ 4) {x : ℕ} (hx : 0 < x) :
    (x:ℝ)^((i:ℝ)/j+ε/2) ≤ (A.term x i j:ℝ) ∧
    (A.term x i j:ℝ) ≤ (2:ℝ)^(ε+5)*(x:ℝ)^((i:ℝ)/j+ε) := by
  have h₁ : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hp := h.pos
  have e : ((i*A.denominator+j*A.numerator : ℕ):ℝ) / ((j*A.denominator : ℕ):ℝ) =
      (i:ℝ)/j + (A.numerator:ℝ)/A.denominator := by
    push_cast
    field_simp
  obtain ⟨hl,hu⟩ := rounded_spec hx (i*A.denominator+j*A.numerator) (Nat.mul_pos hj hp)
  rw [e] at hl hu
  refine ⟨(Real.rpow_le_rpow_of_exponent_le h₁ (add_le_add_right h.lower _)).trans hl,
    hu.trans ?_⟩
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hi,h.upper])
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [h.upper])

theorem Window.work (h : Window A ε) (hD : 0 < D) (ha : D ≤ (A.scale:ℝ))
    (n p m : ℕ) (full : Bool) :
    D*((extent n p m:ℝ)^(9/4+ε/2)+(width m:ℝ)^(exponent full (ε/2))) ≤
        (A.work n p m full:ℝ) ∧
    (A.work n p m full:ℝ) ≤ (A.scale:ℝ)*(2:ℝ)^(ε+5)*
      ((extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε)) := by
  have hn : 0 < extent n p m := by unfold extent;omega
  have hm : 0 < width m := by unfold width;omega
  have hn' := h.term 9 4 (by decide) (by norm_num) hn
  norm_num only [Nat.cast_ofNat] at hn'
  let W := if full then A.term (width m) 7 2 else A.term (width m) 599 200
  have hm' : (width m:ℝ)^(exponent full (ε/2)) ≤ (W:ℝ) ∧
      (W:ℝ) ≤ (2:ℝ)^(ε+5)*(width m:ℝ)^(exponent full ε) := by
    cases full
    · simpa only [W,exponent,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
        h.term 599 200 (by decide) (by norm_num) hm
    · simpa only [W,exponent,↓reduceIte,Nat.cast_ofNat] using
        h.term 7 2 (by decide) (by norm_num) hm
  rw [Config.work,Nat.cast_mul,Nat.cast_add,mul_assoc (A.scale:ℝ),mul_add ((2:ℝ)^(ε+5))]
  exact ⟨mul_le_mul ha (add_le_add hn'.1 hm'.1) (by positivity) (hD.le.trans ha),
    mul_le_mul_of_nonneg_left (add_le_add hn'.2 hm'.2) (hD.le.trans ha)⟩

end BudgetInt
end Rank2.Synth
