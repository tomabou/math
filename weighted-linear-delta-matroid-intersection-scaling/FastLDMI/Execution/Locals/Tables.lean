import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Notation
import FastLDMI.Execution.Boundary.Memory
import FastLDMI.Execution.Boundary.Move

/-! # Digit decoding, terminal initialization and adding two price arrays -/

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

def decode (l : Source m i K Γ (ℤ)) (c : Source m i K Γ (I → ℤ)) :
    Plan m i K Γ (I → ℤ) :=
  .right <|
    .bind (.read (.digit (.old c) .last)) <|  -- x
    .bind (.read (.half .last)) <|  -- y
    .bind (.read (.half .last)) <|  -- z
    .read (.plus .last (.back4 l))

theorem decode_eq (p : Bank m i K) (ρ : Γ)
    (l : Source m i K Γ (ℤ)) (c : Source m i K Γ (I → ℤ)) :
    Plan.eval p (decode l c) ρ =
      Boundary.decode p (l.val p ρ) (c.val p ρ) := by
  rfl

def terminal (s : Source m i K Γ (Entry.Seed m i K)) :
    Plan m i K Γ (T → ℤ) :=
  .left <|
    .bind (.seal (.left .last)) <|  -- t
    .bind (.read (.entry (.field .seedPrices (.back2 s)) .last)) <|  -- x
    .read (.negative .last)

theorem terminal_eq (p : Bank m i K) (ρ : Γ)
    (s : Source m i K Γ (Entry.Seed m i K)) :
    Plan.eval p (terminal s) ρ =
      Boundary.terminal p (s.val p ρ) := by
  rfl

def sumPrices (b : Source m i K Γ (T → ℤ)) (d : Source m i K Γ (T → ℤ)) :
    Plan m i K Γ (T → ℤ) :=
  .left <|
    .bind (.read (.tip (.old b) .last)) <|  -- x
    .bind (.read (.tip (.back2 d) (.old .last))) <|  -- y
    .read (.plus (.old .last) .last)

theorem sumPrices_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (T → ℤ)) (d : Source m i K Γ (T → ℤ)) :
    Plan.eval p (sumPrices b d) ρ =
      Boundary.sumPrices p (b.val p ρ) (d.val p ρ) := by
  rfl

end
end FastLDMI.Locals
