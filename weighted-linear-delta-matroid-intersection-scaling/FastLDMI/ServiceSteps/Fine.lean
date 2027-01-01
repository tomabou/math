import FastLDMI.ServiceSteps.Segments
import FastLDMI.Audit.DemandTrace.Prepare
import FastLDMI.Audit.DemandTrace.Solve

/-! # Entering the cache and the root search from recorded operands -/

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

def Setup.device (s : Setup m i K) : Audit.DemandTrace.Device T I K s.ctrl.val.slots :=
  Audit.DemandTrace.make s.rig
    (s.hw.plan m i s.N s.ctrl.val.useTies s.src) (ordinal _) (ordinal _)
    s.valid.functional s.ctrl.val.width

theorem prepared (s : Setup m i K) (q : RequestT) :
    Audit.DemandTrace.Exact s.device (Audit.DemandTrace.prepare s.device q)
      (s.rig.prepare q) := Audit.DemandTrace.prepare_exact s.device q

theorem searched (s : Setup m i K) (x : Found) :
    Audit.DemandTrace.Exact s.device (Audit.DemandTrace.solve s.device x) (s.find x) :=
  Audit.DemandTrace.solve_exact s.device x

/-- Only syntax and arguments. The price is determined by the fixed
program and the operation, never by a charge attached to the trace. -/
inductive Fine (m i : ℕ) (K : Type) : Type 1 where
  | keep : Item m i K → Fine m i K
  | entry : Audit.DemandTrace.Item (Tips m i) (Fin i) K → Fine m i K

def price (p : Bank m i K) (s : Setup m i K) : Fine m i K → ℕ
  | .keep t => charge p s t
  | .entry t => Audit.DemandTrace.ticks s.device t

def fineCost (p : Bank m i K) (s : Setup m i K) (l : List (Fine m i K)) :=
  (l.map (price p s)).sum

def unwrap (s : Setup m i K) : Item m i K → List (Fine m i K)
  | .procedure (.prepare x) => (Audit.DemandTrace.prepare s.device x).path.map Fine.entry
  | .procedure (.solve x) => (Audit.DemandTrace.solve s.device x).path.map Fine.entry
  | x => [.keep x]

def lower (s : Setup m i K) (w : Trace m i K) := w.flatMap (unwrap s)

end
end FastLDMI.ServiceSteps
