import NR15.Band.Wide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}


def major (R G : ℕ) := if G^3 ≤ R then roof G else roof (roof (R/G+1))

theorem floor_ratio (h : 0 < G) (t : G ≤ R) :
    (R:ℝ)/G ≤ (↑(R/G+1:ℕ):ℝ) ∧ (↑(R/G+1:ℕ):ℝ) ≤ 2*((R:ℝ)/G) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ)<G),
    ← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<G)]
  exact ⟨by exact_mod_cast Bands.cover R h, by exact_mod_cast Bands.modest h t⟩

theorem major_ok (a₀ : 1 < R) (p₁ : 0 < G) (t : G ≤ R) :
    (R:ℝ) ^ ell (Short.level R G) ≤ major R G ∧
      (major R G:ℝ) ≤ 4*(R:ℝ) ^ ell (Short.level R G) := by
  simp only [ell,pow_link a₀ p₁,major]
  split
  · rw [div_eq_mul_one_div,rpow_mul (by positivity : (0:ℝ)≤R),Short.pow_level a₀ p₁,
      ← sqrt_eq_rpow]
    have v := Short.roof_size G p₁
    exact ⟨v.1,v.2.trans (by gcongr;norm_num)⟩
  let n := R/G+1
  have n₁ : 0 < n := Nat.succ_pos _
  have y : (R:ℝ)^((1-Short.level R G)/4) = √(√((R:ℝ)/G)) := by
    rw [show (1-Short.level R G)/4 = (1-Short.level R G)*(1/2)*(1/2) by ring,
      rpow_mul (by positivity : (0:ℝ)≤R),rpow_mul (by positivity : (0:ℝ)≤R),
      rpow_sub (by positivity : (0:ℝ)<R),rpow_one,Short.pow_level a₀ p₁,
      ← sqrt_eq_rpow,← sqrt_eq_rpow]
  rw [y]
  obtain ⟨x₁,x₂⟩ := floor_ratio p₁ t
  obtain ⟨h₁,h₂⟩ := Short.roof_size n n₁
  obtain ⟨v₁,v₂⟩ := Short.roof_size _ (roof_pos n)
  refine ⟨(sqrt_le_sqrt ((sqrt_le_sqrt x₁).trans h₁)).trans v₁,v₂.trans ?_⟩
  have h : √(n:ℝ) ≤ 2*√((R:ℝ)/G) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity,x₂.trans (by gcongr;norm_num)⟩
  have e : √(roof n:ℝ) ≤ 2*√(√((R:ℝ)/G)) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [h₂,h]⟩
  change 2*√(roof n:ℝ) ≤ _
  linarith only [e]

theorem regime (R G : ℕ) : G ≤ major R G ^ 2 ∨ R ≤ (major R G)^4*G := by
  unfold major
  split
  · left;rw [sq];exact roof_sq _
  right
  let n := R/G+1
  have y : n ≤ roof (roof n)^4 := by
    rw [show 4=2*2 by rfl,pow_mul,sq,sq]
    exact (roof_sq n).trans (Nat.mul_le_mul (roof_sq _) (roof_sq _))
  rename_i v
  have g : 0 < G := Nat.pos_of_ne_zero fun e => v (by simp [e])
  exact (Bands.cover _ g).trans (Nat.mul_le_mul_right _ y)


end NR15.Band
