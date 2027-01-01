import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Notation
import FastLDMI.Execution.Boundary.Pivot

/-! # A tagged index, a single selected membership test and restoration -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]

def pivotBit (active : Source m i K Γ (Finset T))
    (s : Source m i K Γ (Finset I))
    (j : Source m i K Γ (V)) :
    Plan m i K Γ (Bool) :=
  .view j
    (
      .bind (.read (.maskTip (.old active) .last)) <|  -- z
      .choose .last
        (
          .read (.flag false))
        (
          .read (.flag true)))
    (
      .view .last
        (
          .read (.maskDigit (.back2 s) .last))
        (
          .read (.maskDigit (.back2 s) .last)))

theorem pivotBit_eq (p : Bank m i K) (ρ : Γ)
    (active : Source m i K Γ (Finset T)) (s : Source m i K Γ (Finset I)) (j : Source m i K Γ (V)) :
    Plan.eval p (pivotBit active s j) ρ =
      Boundary.pivotBit p (active.val p ρ) (s.val p ρ) (j.val p ρ) := by
  rfl

def restore (a : Source m i K Γ (Mat V K)) (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mat V K) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .snap (.old x)))) <|  -- s
  .bind (.read (.collect (.field .saved .last))) <|  -- v
  .bind (.read (.collect (.field .chosen .last))) <|  -- o
  .bind (.selectBoth <|
    pivotBit (.back4 .last) (.old .last) .last) <|  -- q
  .bind (.invoke (.pivot (.back5 a) .last)) <|  -- t
  .read (.right .last)

theorem restore_eq (p : Bank m i K) (ρ : Γ)
    (a : Source m i K Γ (Mat V K)) (x : Source m i K Γ (Mem)) :
    Plan.eval p (restore a x) ρ =
      Boundary.restore p (a.val p ρ) (x.val p ρ) := by
  rfl

end
end FastLDMI.Locals
