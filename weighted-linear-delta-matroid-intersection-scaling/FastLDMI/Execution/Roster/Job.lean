import FastLDMI.Execution.Roster.Unique
import FastLDMI.Execution.Roster.Project

/-! # Identifying and charging every service occurrence -/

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

/-- With the instruction list fixed, a service instance has exactly
one possible address, and its price splits into the exact charges of
the controls and the method calls, each counted once. -/
def Corresponds (p : Bank m i K) (f : Action m i K) :
    Boundary.Op m i K → List (Word m i K) → Prop
  | .basic x,u => u = [.outer x]
  | .instruction x,u => u = [.line x]
  | .service j,u =>
    (∃! z, Complete p.power z u) ∧
    j.ticks = (u.map controlFee).sum + (u.map (slotFee f)).sum

namespace Matches
variable {f : Action m i K} {e : Boundary.Op m i K} {l : ProgramList b}
    {v : Boundary.Stream m i K} {ls : List (ProgramList b)}

theorem block (h : Matches b f) (s : Standard b) (u : Wires.Block b e l) :
    Corresponds p f e (h.many l) := by
  cases u with
  | outer x => rfl
  | line x => rfl
  | @service j z u g =>
    have t := h.issued z u s j g
    have k := Wires.Block.time_eq (Wires.Block.service g)
    exact ⟨⟨z,t,fun _ e => e.unique t⟩,
      k.symm.trans ((h.time _).symm.trans (total_of_owned p f _ t.1))⟩

theorem allBlocks (h : Matches b f) (s : Standard b)
    (u : List.Forall₂ (Wires.Block b) v ls) :
    List.Forall₂ (Corresponds p f) v (ls.map h.many) := by
  induction u with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h.block s a) ih

end Matches

end
end FastLDMI.Roster
