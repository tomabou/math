import NR15.Root.FareRatio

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
local notation "λ₁" => ratio Q H ε η η'
local notation "a₁" => level N Q G H ε η
local notation "a₂" => level N Q G H ε η'
local notation "v" => kit N Q G H

include e e'
theorem ratio_late (n : Q ≤ G^5) :
    η' = η ∧ λ₁ = 1 :=
  ⟨(e'.late n).2.trans (e.late n).2.symm,by
    rw [ratio,(e'.late n).2.trans (e.late n).2.symm,div_self (ne_of_gt (zero_lt_one.trans_le e.one))]⟩

theorem escrow_expand :
    escrow v a₂ a m = λ₁ * escrow v a₁ a m := by
  by_cases u : G^5 < Q
  · rw [escrow,escrow,empty u,empty u,time,time,scaled e η']
    unfold Gate.Horizon.pledge Gate.Horizon.cash
    ring
  obtain ⟨h,l⟩ := ratio_late e e' (le_of_not_gt u)
  rw [l,h,one_mul]

theorem balance_expand :
    potential v a₂ c D a = λ₁ * potential v a₁ c D a := by
  unfold Gate.Track.potential Gate.Horizon.capital
  exact escrow_expand (m:=Gate.Horizon.value (plan N Q G H) c D a.1.1) e e'

theorem budget_expand :
    budget N Q G H ε η' t n i = λ₁ * budget N Q G H ε η t n i := by
  by_cases u : G^5 < Q
  · rw [budget,budget,marginal,ite_eq_left u,scaled e η']
    unfold Band.value
    ring
  obtain ⟨h,l⟩ := ratio_late e e' (le_of_not_gt u)
  rw [l,h,one_mul]

end NR15.Root.Fare
