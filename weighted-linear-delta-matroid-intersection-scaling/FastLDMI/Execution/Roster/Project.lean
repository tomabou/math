import FastLDMI.Execution.Roster.Reading
import FastLDMI.Execution.Roster.Rules

/-! # Every service segment in the new alphabet has the certified form -/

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

namespace Matches
variable {f : Action m i K} (h : Matches b f) (z : Listing.Label i)
    (l : (atLabel b z).Operands)

theorem preserve (w : Word m i K) (hw : w ∈ h.many (Listing.emit b z l)) :
    owned z w := by
  change w ∈ (l.map (Listing.issue b z)).map h.emit at hw
  rw [List.map_map] at hw
  obtain ⟨x,_,e⟩ := List.mem_map.mp hw
  rw [← e]
  cases x with
  | unit => trivial
  | feed => rfl

theorem preserve_guards :
    ((h.many (Listing.emit b z l)).map controlFee).sum = guards l := by
  have e : (controlFee ∘ h.emit) ∘ Listing.issue b z = weight := by
    funext x; cases x <;> rfl
  change (((l.map (Listing.issue b z)).map h.emit).map controlFee).sum = guards l
  rw [List.map_map,List.map_map,e]; rfl

theorem preserve_trace (e : (atLabel b z).body.Arg = Operand (m:=m) (K:=K) z) :
    (h.many (Listing.emit b z l)).filterMap classify =
      trace (fun x => phase z (cast e x)) l := by
  have t : classify ∘ (h.emit ∘ Listing.issue b z) = kind (fun x => phase z (cast e x)) := by
    funext x
    cases x <;> rfl
  change ((l.map (Listing.issue b z)).map h.emit).filterMap classify = _
  rw [List.map_map,List.filterMap_map,t]; rfl

theorem issued (s : Standard b) (j : Job) (g : Wires.Serves (atLabel b z) j l) :
    Complete p.power z (h.many (Listing.emit b z l)) := by
  obtain ⟨e,t⟩ := s z
  obtain ⟨x,y,_,r⟩ := Wires.serves_iff.mp g
  refine ⟨h.preserve z l,?_⟩
  rw [h.preserve_trace z l e,h.preserve_guards]
  exact t x y l r

end Matches

end
end FastLDMI.Roster
