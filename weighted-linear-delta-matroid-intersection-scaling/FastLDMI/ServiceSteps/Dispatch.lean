import FastLDMI.ServiceSteps.Staged

/-! # The eleven services on their exact operand types -/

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

def dispatch (s : Setup m i K) :
    (z : Listing.Label i) → Roster.Operand (m:=m) (K:=K) z → Effect m i K
  | .harvest, x => scalar (Audit.HarvestTrace.execute (Global.both m i) (ordinal i) m x)
  | .rebuild, x => rebuild s x
  | .watch α, x => watch s α x
  | .batch α, x => batch s α x
  | .prepare α, x => execute s (.page α x)
  | .sizes, x => execute s (.sizes x)
  | .individual, x => execute s (.single x)
  | .trial _, x => moving (Movement.quoteAll (ordinal m) (ordinal i) (ordinal _)
      (Global.both m i) s.hw.kernels.menu x)
  | .advance, x => execute s (.advance x)
  | .high, x => execute s (.high x)
  | .low _, x => moving (Movement.raiseAll (ordinal m) (ordinal _) (Global.both m i)
      s.seed s.hw.kernels.menu x)

theorem dispatch_paid (p : Bank m i K) (s : Setup m i K)
    (z : Listing.Label i) (x : Roster.Operand (m:=m) (K:=K) z) :
    (dispatch s z x).Paid p s (s.original z x) := by
  cases z with
  | harvest =>
    exact scalar_paid p s _ _
      (Audit.HarvestTrace.run_exact (Global.both m i) (ordinal i) m x)
  | rebuild => exact rebuild_paid p s x
  | watch α => exact watch_paid p s α x
  | batch α => exact batch_paid p s α x
  | prepare α => exact execute_paid p s (.page α x)
  | sizes => exact execute_paid p s (.sizes x)
  | individual => exact execute_paid p s (.single x)
  | trial _ =>
    exact moving_paid p s (Movement.quoteAll (ordinal m) (ordinal i) (ordinal _)
      (Global.both m i) s.hw.kernels.menu x)
  | advance => exact execute_paid p s (.advance x)
  | high => exact execute_paid p s (.high x)
  | low _ =>
    exact moving_paid p s (Movement.raiseAll (ordinal m) (ordinal _) (Global.both m i)
      s.seed s.hw.kernels.menu x)

end
end FastLDMI.ServiceSteps
