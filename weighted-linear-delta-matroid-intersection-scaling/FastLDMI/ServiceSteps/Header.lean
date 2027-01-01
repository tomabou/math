import FastLDMI.ServiceSteps.Controls

/-! # The code for the common upper-level prefix -/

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

def headValue (s : Setup m i K) :
    Steps.Evaluation (Controls s.hw.threshold s.N m i s.data.M) :=
  let r := preset s.hw.threshold s.N m i s.data.M
  let v := decode r.val
  ⟨⟨v.value,(decode_exact r.val).1.trans (preset_val _ _ _ _ _)⟩,v.events⟩

def header (s : Setup m i K) : Effect m i K :=
  let v := headValue s
  ⟨.value ⟨_,v.value⟩,[.preset,.scalar .jump] ++ localOps v.events ++
    [.scalar .jump,.scalar .load]⟩

theorem headValue_ok (s : Setup m i K) : (headValue s).value = s.ctrl.val :=
  Subtype.ext ((headValue s).value.property.trans s.ctrl.val.property.symm)

theorem header_paid (p : Bank m i K) (s : Setup m i K) :
    (header s).Paid p s ⟨_,s.ctrl⟩ := by
  refine ⟨?_,?_⟩
  · exact congrArg (fun v : Controls s.hw.threshold s.N m i s.data.M =>
      Movement.Observation.value ⟨_,v⟩) (headValue_ok s)
  · dsimp only [header,headValue,Token.ticks]
    rw [sum_append,sum_append,sum_local,(decode_exact _).2]
    have d := (Audit.ListingErase.stamp_pay s.hw.threshold s.N m i s.data.M).2
    simp only [Pulse.bind_time,unpack_time] at d
    simp only [sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,charge,Setup.ctrl,d]
    omega

end
end FastLDMI.ServiceSteps
