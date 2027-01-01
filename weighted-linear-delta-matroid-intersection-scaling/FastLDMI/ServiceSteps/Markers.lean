import FastLDMI.ServiceSteps.Stream

/-! # Recovering setup, page, and demand calls from the recorded items -/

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

open Roster

/-- Only the opcodes themselves are inspected. There is no phase field
or call counter in an item. -/
def marker : Item m i K → Option Roster.Phase
  | .preset => some .setup
  | .procedure (.prepare _) => some .prepare
  | .procedure (.solve _) => some .solve
  | .procedure (.page _ u) => some (pagePhase u)
  | _ => none

def visible : Roster.Phase → Option Roster.Phase
  | .setup => some .setup
  | .prepare => some .prepare
  | .solve => some .solve
  | .start => some .start
  | .expand => some .expand
  | .commit => some .commit
  | _ => none

def markers (l : Trace m i K) := l.filterMap marker

theorem markers_append (l l' : Trace m i K) :
    markers (l ++ l') = markers l ++ markers l' := by
  exact List.filterMap_append

theorem local_blind (e : List Steps.Event) :
    markers (localOps (m:=m) (i:=i) (K:=K) e) = [] := by
  induction e with
  | nil => rfl
  | cons e l ih => exact ih

theorem marked_blind (r : Audit.MarkedTrace.Run T I K A) :
    markers (marked r).trace = [] := by
  change markers (r.path.map Item.marked) = []
  induction r.path with
  | nil => rfl
  | cons e l ih => exact ih

theorem moving_blind (r : Movement.Log V T W K A) :
    markers (moving r).trace = [] := by
  change markers (r.path.map Item.moving) = []
  induction r.path with
  | nil => rfl
  | cons e l ih => exact ih

theorem header_visible (s : Setup m i K) :
    markers (header s).trace = [.setup] := by
  simp only [header,markers_append,local_blind]
  rfl

end
end FastLDMI.ServiceSteps
