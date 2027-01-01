import FastLDMI.Movement.Compatible
import FastLDMI.Execution.Roster.Tape

/-! # What is preserved by each replacement, including branch and return values -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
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

open Tier.Emit
variable {g : Hardware}

inductive Observation where
  | outer (e : CallTree.Simple)
  | direct (op : Boundary.UnitOp)
  | control (e : Steps.Event)
  | value (y : Σ U : Type, U)

def observe : Token → Observation
  | .outer e => .outer e
  | .localStep op => .direct op
  | .control e => .control e
  | .expr q => .value ⟨_,q.val⟩

structure Refines (a b : Token) : Prop where
  value : observe a = observe b
  cost : a.ticks ≤ b.ticks
  positive : 0 < b.ticks → 0 < a.ticks

theorem identical (a : Token) : Refines a a := ⟨rfl,le_rfl,id⟩

variable {f g' : Roster.Action m i K}

theorem Coverage.word (h : Coverage f g') (p : Bank m i K) (w : Word m i K) :
    Refines (Roster.read p f w) (Roster.read p g' w) := by
  cases w with
  | service z x =>
    have e := h z x
    exact ⟨congrArg Observation.value e.value,e.cost,e.positive⟩
  | _ => exact identical _

theorem Coverage.stream (h : Coverage f g') (p : Bank m i K) (l : List (Word m i K)) :
    List.Forall₂ Refines (l.map (Roster.read p f)) (l.map (Roster.read p g')) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h.word p a) ih

end
end FastLDMI.Movement
