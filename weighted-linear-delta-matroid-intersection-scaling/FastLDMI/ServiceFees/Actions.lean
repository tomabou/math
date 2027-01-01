import FastLDMI.ServiceSteps.Bounded

/-! # Positive charges for control, trial and low-price primitives -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Audit.MarkedTrace (Run)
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
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

theorem link_pos (p : Pulse A) (f : A → Pulse B) : 0 < (p >>= f).time := by
  rw [Pulse.bind_time]
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem call_pos (r : MM.Result A) : 0 < (Pulse.invoke r).time := by
  rw [Pulse.invoke_time]
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem movement_pos (b : Movement.Item V T W K) : 0 < Movement.ticks b := by
  cases b with
  | step => exact Nat.zero_lt_one
  | call p =>
    cases p with
    | short =>
      simp only [Movement.ticks,Movement.perform,ClosedCapsule.short]
      exact Nat.add_pos_right _ (Nat.succ_pos _)
    | long =>
      simp only [Movement.ticks,Movement.perform,ClosedCapsule.long]
      exact Nat.add_pos_right _ (Nat.succ_pos _)
    | grid =>
      simp only [Movement.ticks,Movement.perform,Global.Sweep.doubled]
      exact link_pos _ _

theorem preset_pos (s : Setup m i K) :
    0 < (Global.Spiral.preset s.hw.threshold s.N m i s.data.M).time := by
  rw [Global.Spiral.preset]
  exact link_pos _ _

end
end FastLDMI.ServiceSteps
