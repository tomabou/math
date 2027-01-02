import NR15.Root.FareLevel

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

variable (e' : Band.Setup N Q G H z' η' ε) (inc : η ≤ η')
def ratio (Q H : ℕ) (ε η η' : ℝ) := rate Q H ε η' / rate Q H ε η

include e
theorem search_nonneg (f : Fits Q z D) :
    0 ≤ Gate.Track.search (plan N Q G H) D P (level N Q G H ε η).τ n := by
  have p := Gate.Horizon.single_pos (rates e f) n
  have b := Gate.Horizon.cash_nonneg (plan N Q G H) (context e).one
  unfold Gate.Track.search Gate.Horizon.spent
  apply add_nonneg _ (by positivity)
  apply add_nonneg _ zero_le_one
  exact add_nonneg (mul_nonneg (by positivity) p) (mul_nonneg (by positivity) b)

omit e in
theorem empty (u : G^5 < Q) :
    Gate.Track.reserve (kit N Q G H) (level N Q G H ε η) a = 0 := by
  simp [Gate.Track.reserve,level,u,Gate.Rebase.funds,Gate.Panel.deposit]

include inc
theorem lift : 1 ≤ ratio Q H ε η η' := by
  unfold ratio
  rw [le_div_iff₀ (zero_lt_one.trans_le e.one),one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Short.radix e.pos).le inc) (by norm_num))
    (zero_le_one.trans e.fx)

omit inc in
theorem scaled (η' : ℝ) :
    rate Q H ε η' = ratio Q H ε η η' * rate Q H ε η :=
  (div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le e.one))).symm

end NR15.Root.Fare
