import FastLDMI.ServiceSteps.Items

/-! # Pairing the observed result with the recorded operations -/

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

structure Effect (m i : ℕ) (K : Type) where
  result : Movement.Observation
  trace : Trace m i K

def Effect.Meets (e : Effect m i K) (p : Bank m i K) (s : Setup m i K)
    (t : Token) : Prop :=
  e.result = Movement.observe t ∧ sum p s e.trace = t.ticks

def Effect.Paid (e : Effect m i K) (p : Bank m i K) (s : Setup m i K)
    (q : Payment) : Prop :=
  e.Meets p s (.expr q.2)

def scalar (r : Steps.Evaluation A) : Effect m i K :=
  ⟨.value ⟨A,r.value⟩,localOps r.events⟩

theorem scalar_paid (p : Bank m i K) (s : Setup m i K)
    (r : Steps.Evaluation A) (q : Pulse A) (h : r.Emits q.val q.time) :
    (scalar r).Paid p s ⟨A,q⟩ := by
  refine ⟨?_,(sum_local p s _).trans h.2⟩
  exact congrArg (fun v : A => Movement.Observation.value ⟨A,v⟩) h.1

def execute (s : Setup m i K) (a : Procedure m i K) : Effect m i K :=
  ⟨.value (Movement.answer (work s a)),[.procedure a]⟩

theorem execute_paid (p : Bank m i K) (s : Setup m i K) (a : Procedure m i K) :
    (execute s a).Paid p s (work s a) :=
  ⟨rfl,Nat.add_zero _⟩

end
end FastLDMI.ServiceSteps
