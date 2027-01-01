import FastLDMI.ServiceSteps.Procedures

/-! # Single-step instructions and calls on saved operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Audit.MarkedTrace (Run)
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
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

/-- An item is a primitive or a fixed routine with its arguments. No
constructor accepts a free charge for its own execution. -/
inductive Item (m i : ℕ) (K : Type) : Type 1 where
  | outer : CallTree.Simple → Item m i K
  | localStep : Boundary.UnitOp → Item m i K
  | control : Steps.Event → Item m i K
  | scalar : Steps.Event → Item m i K
  | boundary {A : Type} : Boundary.Method m i K A → Item m i K
  | marked : Audit.MarkedTrace.Item (Tips m i) (Fin i) K → Item m i K
  | moving : Movement.Item (Axes (Tips m i) (Fin i)) (Tips m i) (Fin m) K → Item m i K
  | preset : Item m i K
  | procedure : Procedure m i K → Item m i K

abbrev Trace (m i : ℕ) (K : Type) := List (Item m i K)

def charge (p : Bank m i K) (s : Setup m i K) : Item m i K → ℕ
  | .outer _ | .localStep _ | .control _ | .scalar _ => 1
  | .boundary a => (Boundary.run p a).time
  | .marked a => Audit.MarkedTrace.ticks s.controller a
  | .moving a => Movement.ticks a
  | .preset => (Global.Spiral.preset s.hw.threshold s.N m i s.data.M).time
  | .procedure a => (work s a).2.time

def sum (p : Bank m i K) (s : Setup m i K) (l : Trace m i K) :=
  (l.map (charge p s)).sum

def localOps (e : List Steps.Event) : Trace m i K := e.map Item.scalar

theorem sum_append (p : Bank m i K) (s : Setup m i K) (l r : Trace m i K) :
    sum p s (l ++ r) = sum p s l + sum p s r := by simp [sum]

theorem sum_local (p : Bank m i K) (s : Setup m i K) (e : List Steps.Event) :
    sum p s (localOps e) = e.length := by
  induction e with
  | nil => rfl
  | cons i l ih =>
    change 1 + sum p s (localOps l) = _
    rw [ih, List.length_cons, Nat.add_comm]

end
end FastLDMI.ServiceSteps
