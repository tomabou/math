import FastLDMI.Execution.Roster.TrialLoop

/-! # One setup, five operations per round and the measured cost of control -/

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

theorem batch (w : Session A U F X) (bnd : Data (Fin n) L)
    (D : ℕ) (α : Fin i → ℤ) {x y : A} {l : Script (Demand.Arg A U F X)}
    (e : (Demand.body w bnd).run x y l) :
    Fits D (.batch α) (trace (first trialPhase) (Listing.prepend l))
      (guards (Listing.prepend l)) := by
  obtain ⟨u,h,g⟩ := e
  obtain ⟨k,d,c,t⟩ := batch_form h
  rw [prefix_trace,prefix_guards,g,trace_next,trace_next,guards_next,guards_next,d]
  refine ⟨k,?_,?_⟩
  · rw [Demand.startOps,Demand.successOps,trace_skip,trace_skip,
        List.append_nil,List.nil_append]
  · rw [Demand.startOps,Demand.successOps,guards_skip,guards_skip]
    simp only [List.length_cons,List.length_nil]
    omega

end
end FastLDMI.Roster
