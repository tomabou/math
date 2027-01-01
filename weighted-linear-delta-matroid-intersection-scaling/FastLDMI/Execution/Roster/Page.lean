import FastLDMI.Execution.Roster.PageLoop

/-! # The start, nonempty run of expansions and final commit -/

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

theorem page (w : Pages A B C) (R D : ℕ) (α : Fin i → ℤ)
    {a : A × ℕ} {z : C} {l : Script (Page.Arg A B)}
    (e : (Page.body w R D).run a z l) :
    Fits D (.prepare α) (trace pagePhase l) (guards l) := by
  obtain ⟨u,h,g⟩ := e
  obtain ⟨k,d,c,t⟩ := walk_form h
  obtain ⟨a₁,a₂,a₃⟩ := initial_form (B:=B) a
  rw [g,trace_next,guards_next,d,a₁]
  exact ⟨k,rfl,by omega⟩

end
end FastLDMI.Roster
