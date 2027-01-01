import FastLDMI.Execution.Roster.TrialSteps

/-! # Exactly one ordered five-phase cycle for each search attempt -/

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

open Demand
variable {w : Session A U F X} {bnd : Data (Fin n) L} {cap : Cap}
    {x y : A} {l : Script (Demand.Arg A U F X)}

theorem answered_form {g : ℕ} {q : ℕ × ℕ}
    (h : Answered w (x,q) (y,g) l) :
    trace trialPhase l = trial ∧ guards l = 8 := by
  obtain ⟨_,_,_,e⟩ := h
  rw [e]
  exact ⟨rfl,rfl⟩

theorem batch_form (e : Batch w bnd x cap y l) :
    ∃ k, trace trialPhase l = rounds k ∧
      26*(k+1) ≤ guards l + 4 ∧ guards l + 59 ≤ 186*(k+1) := by
  induction e with
  | @done x q y g l go ok =>
    obtain ⟨a,b,c⟩ := one_form bnd q g l
    obtain ⟨d,t⟩ := answered_form go
    exact ⟨0,a.trans d,by omega⟩
  | @more x q v g l u y k go again step tail ih =>
    obtain ⟨s,d,t,r⟩ := ih
    obtain ⟨a,b,c⟩ := one_form bnd q g l
    obtain ⟨h,m⟩ := answered_form go
    obtain ⟨i,j,p⟩ := fail_form (A:=A) (U:=U) (F:=F) (X:=X) bnd q g
    refine ⟨s+1,?_,?_⟩
    · rw [trace_next,trace_next,a,d,h,i,List.append_nil,rounds]
    · rw [guards_next,guards_next]
      omega

end
end FastLDMI.Roster
