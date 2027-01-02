import NR15.Root.FareBoot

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
theorem merge {s : ℝ}
    (c₀ : Z ≤ 15*(N*Q)) (r₀ : (n:ℝ) + s ≤ cost 2 (10*(N*Q)) 0)
    (r₁ : (n':ℝ) ≤ s + cost t Z i + ↑(f*r:ℕ)) :
    (↑(n+(n'+1)):ℝ) ≤ cost (t+3) (25*(N*Q)) i + ↑(f*r:ℕ) := by
  have q₀ : cost 2 (10*(N*Q)) 0 + cost t Z i + ticket N Q G H m ε η 0 0 0 ≤
      cost (t+3) (25*(N*Q)) i := by
    change _ + fee 1 1 0 ≤ _
    unfold score
    rw [←tally_add,←tally_add]
    exact tally_mono e (by omega) (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_add_one]
  linarith only [q₀,r₀,r₁,large (m:=m) e,Nat.cast_nonneg (α:=ℝ) N]

theorem score_mono (w : t ≤ t') (a : Z ≤ Z') (b : i ≤ i') :
    cost t Z i ≤ cost t' Z' i' :=
  tally_mono e (by omega) (by omega) (by omega)

end NR15.Root.Fare
