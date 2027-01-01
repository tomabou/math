import FastLDMI.ServiceFees.Positive

/-! # A lossless split between scalar instructions and named calls -/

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

open Arbor Global.Finder

/-- One event contains only the kind of primitive. The controller
retains the operands needed for each local evaluation. -/
inductive Primitive where
  | outer : CallTree.Simple → Primitive
  | localStep : Boundary.UnitOp → Primitive
  | control : Steps.Event → Primitive
  | scalar : Steps.Event → Primitive
  | marked : Steps.Event → Primitive
  | moving : Steps.Event → Primitive
  | entry : Steps.Event → Primitive

/-- There is no constructor for a result or for a stand-alone duration. -/
inductive Named (m i : ℕ) (K : Type) : Type 1 where
  | boundary {A : Type} : Boundary.Method m i K A → Named m i K
  | marked {A : Type} : Audit.MarkedTrace.Routine (Tips m i) (Fin i) K A → Named m i K
  | moving {A : Type} : Movement.Routine (Axes (Tips m i) (Fin i)) (Tips m i) (Fin m) K A →
      Named m i K
  | preset : Named m i K
  | procedure : Procedure m i K → Named m i K
  | plan : Named m i K
  | form : (Axes (Tips m i) (Fin i) → Axes (Tips m i) (Fin i)) →
      Store (Axes (Tips m i) (Fin i)) K → Square (Tips m i) (Fin i) K →
      (Axes (Tips m i) (Fin i) → Spoke.Cell (Axes (Tips m i) (Fin i)) K) →
      ℕ → Named m i K
  | routine : Slots (Axes (Tips m i) (Fin i)) → Finset (Axes (Tips m i) (Fin i)) →
      Audit.DemandTrace.Arg (Tips m i) (Fin i) K → Named m i K

abbrev Action (m i : ℕ) (K : Type) := Primitive ⊕ Named m i K

def route : Fine m i K → Action m i K
  | .keep (.outer v) => .inl (.outer v)
  | .keep (.localStep v) => .inl (.localStep v)
  | .keep (.control v) => .inl (.control v)
  | .keep (.scalar v) => .inl (.scalar v)
  | .keep (.boundary v) => .inr (.boundary v)
  | .keep (.marked (.step v)) => .inl (.marked v)
  | .keep (.marked (.call v)) => .inr (.marked v)
  | .keep (.moving (.step v)) => .inl (.moving v)
  | .keep (.moving (.call v)) => .inr (.moving v)
  | .keep .preset => .inr .preset
  | .keep (.procedure v) => .inr (.procedure v)
  | .entry (.scalar v) => .inl (.entry v)
  | .entry .plan => .inr .plan
  | .entry (.form j X A z g) => .inr (.form j X A z g)
  | .entry (.routine v H a) => .inr (.routine v H a)

end
end FastLDMI.ServiceSteps
