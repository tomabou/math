import FastLDMI.Execution.Roster.Rules
import FastLDMI.Execution.Roster.Page
import FastLDMI.Execution.Roster.Batch

/-! # Typing the two compound services -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}
open Listing Numeric.Machine
variable {U F L R : Type}

theorem pageService (w : Pages A B C) (R D : ℕ) (α : Fin i → ℤ) :
    Complies D (.prepare α) (Page.body w R D) pagePhase :=
  fun _ _ _ h => page w R D α h

theorem trialService (setup : Pulse Y) (w : Session A U F X)
    (bnd : Data (Fin n) L) (D : ℕ) (α : Fin i → ℤ) :
    Complies D (.batch α) (Listing.bind setup (Demand.body w bnd)) (first trialPhase) := by
  intro x y u e
  obtain ⟨l,h,k⟩ := e
  rw [k]
  exact batch w bnd D α h

end
end FastLDMI.Roster
