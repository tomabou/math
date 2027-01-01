import FastLDMI.Execution.Roster.Inspect
import FastLDMI.Execution.Roster.Fits

/-! # Measured controls of an attempt and its retry -/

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

open Demand Subcalls.Trial Numeric.Dynamic.Doubling

variable (bnd : Data (Fin n) L) (cap : Cap) (g : ℕ)
  (l : Script (Demand.Arg A U F X))

theorem one_form :
    trace trialPhase (Demand.one bnd cap g l) = trace trialPhase l ∧
    guards l + 14 ≤ guards (Demand.one bnd cap g l) ∧
    guards (Demand.one bnd cap g l) ≤ guards l + 119 := by
  have h : (Trial.header bnd cap).events.length ≤ 99 := Steps.prog_bound Doubling.code _
  have e : (success g).events.length ≤ 6 := Steps.prog_bound Doubling.guardCode _
  simp only [Demand.one,numeric,trace_next,trace_skip,List.nil_append,List.append_nil,
    guards_next,guards_skip,List.length_cons,List.length_nil,true_and]
  omega

theorem fail_form :
    let r : Script (Demand.Arg A U F X) := failOps bnd cap g
    trace trialPhase r = [] ∧ 4 ≤ guards r ∧ guards r ≤ 59 := by
  have h : (Trial.change bnd cap g).events.length ≤ 55 := Steps.prog_bound Doubling.changeCode _
  simp only [failOps,numeric,trace_next,trace_skip,List.nil_append,
    guards_next,guards_skip,List.length_cons,List.length_nil,true_and]
  omega

end
end FastLDMI.Roster
