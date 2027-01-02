import NR15.Root.FareMerge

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

variable {p' q' j' i' Z' n' t' l : ℕ}
local notation "kit₀" => Band.kit N Q G H
local notation "fee" => tally N Q G H m ε η
local notation "token" => ticket N Q G H m ε η
local notation "cost" => score N Q G H m ε η


variable {u a₀ a₁ : ℝ} {ur f r b : ℕ}


include e
theorem score_low :
    (N:ℝ)+1 ≤ cost (t+3) (25*(N*Q)) i := by
  apply le_trans (large (m:=m) e)
  change fee 1 1 0 ≤ _
  exact tally_mono e (by omega) (by omega) (by omega)

end NR15.Root.Fare
