import FastLDMI.Execution.Roster.Inspect
import FastLDMI.Execution.Roster.Fits

/-! # The actual initial and expansion controls of a page -/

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

open Page
open Subcalls.Pages

variable (w : Pages A B C) (R D s t : ℕ) (a : A × ℕ) (v : B)

theorem initial_form : trace pagePhase (initial (B:=B) a) = [.start] ∧
    8 ≤ guards (initial (B:=B) a) ∧ guards (initial (B:=B) a) ≤ 14 := by
  have h : (width a.2).events.length ≤ 6 := Steps.prog_bound Margin.firstCode _
  simp only [Page.initial,numeric,trace_next,trace_skip,trace_init,pagePhase,List.nil_append,
    List.append_nil,guards_next,guards_skip,guards_init,List.length_cons,List.length_nil,true_and]
  omega

theorem attempt_form : trace pagePhase (Page.attempt w R D s t v) = [.expand] ∧
    11 ≤ guards (Page.attempt w R D s t v) ∧
    guards (Page.attempt w R D s t v) ≤ 17 + checkBound D := by
  have h : (increase R s).events.length ≤ 6 := Steps.prog_bound Margin.stepCode _
  have e : (decideNext R D t (w.walk R s v).val.2).events.length ≤ checkBound D :=
    Steps.prog_bound (Margin.testCode D) _
  simp only [Page.attempt,numeric,trace_next,trace_skip,trace_init,pagePhase,List.nil_append,
    List.append_nil,guards_next,guards_skip,guards_init,List.length_cons,List.length_nil,true_and]
  omega

end
end FastLDMI.Roster
