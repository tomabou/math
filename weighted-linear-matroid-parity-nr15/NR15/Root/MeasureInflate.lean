import NR15.Root.MeasureGood

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

variable (h : Good N R g ε)

theorem pad_one (N : ℕ) : (1:ℝ) ≤ pad N := by exact_mod_cast pad_pos N

theorem sqrt_push (x : m ≤ n*pad N) :
    √(m:ℝ) ≤ (pad N:ℝ)*√(n:ℝ) := by
  have u := sqrt_le_sqrt (Nat.cast_le.mpr x)
  rw [Nat.cast_mul,sqrt_mul (by positivity),mul_comm] at u
  refine u.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (pad_one N) (by decide)⟩

theorem inflate :
    Band.weight (dark N R) (trials N R g) W j ≤ (pad N:ℝ)^2 * Band.weight R g W j := by
  have a := mul_le_mul_of_nonneg_left (sqrt_push (N:=N) (trials_below (N:=N) (g:=g) (R:=R)))
    (show 0 ≤ (R:ℝ)*pad N by positivity)
  have b := (sqrt_push (N:=N) (n:=R) (m:=dark N R) le_rfl).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (pad_one N) (by decide : 2 ≠ 0))
      (sqrt_nonneg (R:ℝ)))
  have q := mul_le_mul_of_nonneg_right b (show 0 ≤ (W:ℝ)+j by positivity)
  unfold Band.weight dark at *
  push_cast at q ⊢
  linarith only [a,q]

end NR15.Root.Measure
