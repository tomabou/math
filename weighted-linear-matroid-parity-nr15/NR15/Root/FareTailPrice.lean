import NR15.Root.FareTail

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable (basis : Basis N Q R g G H ε) (peak : Peak R g W)
variable {s r a d L b ℓ : ℕ} {u v C : ℝ}

theorem tail_add (w : (Q:ℝ)^η*i ≤ √(Q:ℝ)*repeated Q G i j) (s : Band.Setup N Q G H z η ε) :
    budget N Q G H ε η 0 0 i ≤
    10000000000000000000 * extraRate N Q H ε * (√(Q:ℝ)*repeated Q G i j) := by
  have w₀ := s.fx
  have a := mul_le_mul_of_nonneg_left (value_upper s.one H)
    (show 0 ≤ 10*(i:ℝ)*N by positivity)
  have b := mul_le_mul_of_nonneg_left w
    (show 0 ≤ extraRate N Q H ε by unfold extraRate;positivity)
  have c : 0 ≤ extraRate N Q H ε * (√(Q:ℝ)*repeated Q G i j) :=
    by unfold extraRate;positivity
  have d : 2*i*marginal N Q G H ε ≤
      2000000000 * extraRate N Q H ε * (√(Q:ℝ)*repeated Q G i j) := by
    unfold marginal repeated
    split
    · rw [mul_zero];unfold extraRate;positivity
    have h : (1:ℝ) ≤ ((H:ℝ)+1)^2 := one_le_pow₀ (by simp)
    have q := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (N:ℝ)*factor Q H ε * (√(Q:ℝ)*i) by positivity)
    unfold pivot extraRate
    linarith only [q]
  unfold extraRate at *
  unfold budget
  unfold Band.rate at a ⊢
  push_cast
  linarith only [a,b,c,d]

end NR15.Root.Fare
