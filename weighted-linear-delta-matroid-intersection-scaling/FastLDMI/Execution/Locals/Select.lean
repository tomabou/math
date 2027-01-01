import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Notation
import FastLDMI.Execution.Boundary.Renew
import FastLDMI.Execution.Boundary.Install

/-! # Binding the tested bit to each update or weight adjustment -/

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

def renew (c : Source m i K Γ (I → Scaling.Mark)) :
    Plan m i K Γ (I → Scaling.Mark) :=
  .right <|
    .bind (.read (.mark (.old c) .last)) <|  -- v
    .bind (.read (.collect (.field .scalar .last))) <|  -- z
    .seal (.mark .last)

theorem renew_eq (p : Bank m i K) (ρ : Γ)
    (c : Source m i K Γ (I → Scaling.Mark)) :
    Plan.eval p (renew c) ρ =
      Boundary.renew p (c.val p ρ) := by
  rfl

def weights (a : Source m i K Γ (I → ℤ)) (c : Source m i K Γ (I → Scaling.Mark)) :
    Plan m i K Γ (I → ℤ) :=
  .right <|
    .bind (.read (.mark (.old c) .last)) <|  -- v
    .bind (.read (.collect (.field .scalar .last))) <|  -- z
    .bind (.read (.digit (.back3 a) (.back2 .last))) <|  -- y
    .bind (.read (.minus .last (.old .last))) <|  -- b
    .bind (.read (.plus .last .last)) <|  -- u
    .read (.plus .last .last)

theorem weights_eq (p : Bank m i K) (ρ : Γ)
    (a : Source m i K Γ (I → ℤ)) (c : Source m i K Γ (I → Scaling.Mark)) :
    Plan.eval p (weights a c) ρ =
      Boundary.weights p (a.val p ρ) (c.val p ρ) := by
  rfl

def remaining (u : Source m i K Γ (Finset T)) (t : Source m i K Γ (Finset T)) :
    Plan m i K Γ (Finset T) :=
  .selectLeft <|
    .bind (.read (.maskTip (.old t) .last)) <|  -- z
    .choose .last
      (
        .read (.flag false))
      (
        .read (.maskTip (.back2 u) (.old .last)))

theorem remaining_eq (p : Bank m i K) (ρ : Γ)
    (u : Source m i K Γ (Finset T)) (t : Source m i K Γ (Finset T)) :
    Plan.eval p (remaining u t) ρ =
      Boundary.remaining p (u.val p ρ) (t.val p ρ) := by
  rfl

def prices (b : Source m i K Γ (T → ℤ)) (t : Source m i K Γ (Finset T)) :
    Plan m i K Γ (T → ℤ) :=
  .left <|
    .bind (.read (.maskTip (.old t) .last)) <|  -- z
    .choose .last
      (
        .read .zero)
      (
        .read (.tip (.back2 b) (.old .last)))

theorem prices_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (T → ℤ)) (t : Source m i K Γ (Finset T)) :
    Plan.eval p (prices b t) ρ =
      Boundary.prices p (b.val p ρ) (t.val p ρ) := by
  rfl

end
end FastLDMI.Locals
