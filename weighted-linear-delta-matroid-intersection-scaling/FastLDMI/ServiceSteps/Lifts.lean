import FastLDMI.ServiceSteps.Effect

/-! # Transporting the two routine languages without discarding local events -/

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

theorem sum_marked (p : Bank m i K) (s : Setup m i K)
    (l : Audit.MarkedTrace.Path T I K) :
    sum p s (l.map Item.marked) = Audit.MarkedTrace.units s.controller l := by
  simp only [sum,List.map_map]
  rfl

theorem sum_moving (p : Bank m i K) (s : Setup m i K)
    (l : Movement.Path V T W K) :
    sum p s (l.map Item.moving) = Movement.units l := by
  simp only [sum,List.map_map]
  rfl

def marked (r : Audit.MarkedTrace.Run T I K A) : Effect m i K :=
  ⟨.value ⟨A,r.value⟩,r.path.map Item.marked⟩

theorem marked_paid (p : Bank m i K) (s : Setup m i K)
    (r : Audit.MarkedTrace.Run T I K A) (q : Pulse A)
    (h : Audit.MarkedTrace.Exact s.controller r q) :
    (marked r).Paid p s ⟨A,q⟩ :=
  ⟨congrArg (fun v : A => Movement.Observation.value ⟨A,v⟩) h.1,
    (sum_marked p s r.path).trans h.2⟩

def moving (r : Movement.Log V T W K A) : Effect m i K :=
  ⟨.value ⟨A,r.value⟩,.scalar .jump :: r.path.map Item.moving⟩

theorem moving_paid (p : Bank m i K) (s : Setup m i K) (r : Movement.Log V T W K A) :
    (moving r).Paid p s ⟨A,Pulse.invoke r.result⟩ :=
  ⟨rfl,congrArg (1 + ·) (sum_moving p s r.path)⟩

end
end FastLDMI.ServiceSteps
