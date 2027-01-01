import FastLDMI.Execution.Roster.Phase

/-! # Projecting an operand script to phases and individual controls -/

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

def kind (f : X → Phase) : Command X → Option Phase
  | .unit _ => none
  | .feed x => some (f x)

def weight : Command X → ℕ
  | .unit _ => 1
  | .feed _ => 0

def trace (f : X → Phase) (l : Script X) := l.filterMap (kind f)
def guards (l : Script X) := (l.map weight).sum

variable (f : X → Phase) (a b : Script X) (x : X)

theorem trace_init : trace f (input x) = [f x] := rfl
theorem trace_next : trace f (a ++ b) = trace f a ++ trace f b :=
  List.filterMap_append
theorem trace_skip (l : List Steps.Event) : trace f (basic l) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ h => exact h

theorem guards_init : guards (input x) = 0 := rfl
theorem guards_next : guards (a ++ b) = guards a + guards b := by
  rw [guards,List.map_append,List.sum_append]
  rfl
theorem guards_skip (l : List Steps.Event) : guards (X:=X) (basic l) = l.length := by
  induction l with
  | nil => rfl
  | cons e l h =>
    rw [show basic (X:=X) (e::l) = basic [e] ++ basic l from rfl,guards_next,h,
      List.length_cons,show guards (X:=X) (basic [e]) = 1 from rfl,Nat.add_comm]

theorem prefix_trace : trace (first f) (prepend a) = .setup :: trace f a := by
  have u : kind (first f) ∘ later = kind f := by funext t; cases t <;> rfl
  change _ :: (a.map later).filterMap (kind (first f)) = _
  rw [List.filterMap_map,u]
  rfl

theorem prefix_guards : guards (prepend a) = 1 + guards a := by
  have u : weight ∘ later (X:=X) = weight := by funext t; cases t <;> rfl
  rw [guards,Listing.prepend,List.map_cons,List.map_cons,List.map_map,u,List.sum_cons,List.sum_cons]
  exact Nat.zero_add _

end
end FastLDMI.Roster
