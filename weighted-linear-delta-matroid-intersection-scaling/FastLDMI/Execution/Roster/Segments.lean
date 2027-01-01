import FastLDMI.Execution.Roster.Job

/-! # Recovering the sequence of complete service segments -/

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

def isService : Word m i K → Bool
  | .control _ | .service _ _ => true
  | _ => false

def services (q : List (Word m i K)) := q.filter isService

namespace Matches
variable {f : Action m i K} {js : List Job} {ss : List (Segment b)}

theorem filtered (h : Matches b f) (l : ProgramList b) :
    services (h.many l) = h.many (internal l) := by
  change (l.map h.emit).filter isService = (l.filter Listing.inside).map h.emit
  rw [List.filter_map]
  have e : isService ∘ h.emit = Listing.inside := by funext x; cases x <;> rfl
  rw [e]

theorem runs (h : Matches b f) (s : Standard b) (r : Paired js ss) :
    List.Forall₂ (fun j q => Corresponds p f (.service j) q)
      js ((ss.map Segment.words).map h.many) ∧
    (ss.map Segment.words).map Listing.time = js.map Job.ticks := by
  induction r with
  | nil => exact ⟨.nil,rfl⟩
  | @cons j u t us h₁ _ ih =>
    have e : Wires.Block b (.service j) u.words := Wires.Block.service (Wires.serves_iff.mpr h₁)
    exact ⟨.cons (h.block s e) ih.1,congrArg₂ List.cons (Segment.time h₁) ih.2⟩

end Matches

end
end FastLDMI.Roster
