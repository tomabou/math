import FastLDMI.Execution.Roster.PageSteps

/-! # Bounds and phase order for every finite pass of a growth request -/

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
variable {w : Pages A B C} {R D s t : ℕ} {a : A × ℕ} {y : B} {z : C}
    {l : Script (Page.Arg A B)}

theorem walk_form (e : Walk w R D y s t z l) :
    ∃ k, trace pagePhase l = List.replicate (k+1) .expand ++ [.commit] ∧
      4 + 15*(k+1) ≤ guards l ∧ guards l ≤ 4 + (21 + checkBound D)*(k+1) := by
  induction e with
  | @done y s p v q go stop =>
    obtain ⟨a,b,c⟩ := attempt_form w R D s p y
    refine ⟨0,?_,?_⟩
    · rw [trace_next,a]; rfl
    · rw [guards_next,show guards (Page.commit (A:=A) s p v) = 8 from rfl,Nat.mul_one]
      omega
  | @more y s p v q x l go yes tail ih =>
    obtain ⟨k,a,b,c⟩ := ih
    obtain ⟨d,f,g⟩ := attempt_form w R D s p y
    refine ⟨k+1,?_,?_⟩
    · rw [trace_next,trace_next,d,a,List.replicate_succ (n:=k+1)]
      rfl
    · rw [guards_next,guards_next,show guards (Page.repeatStep (A:=A) (B:=B)) = 4 from rfl,
        Nat.mul_succ (21 + checkBound D)]
      omega

end
end FastLDMI.Roster
