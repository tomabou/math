import FastLDMI.ServiceSteps.Word

/-! # Reading responses, block prices, and the complete operation sequence -/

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

def responses (l : List (Effect m i K)) : List Movement.Observation :=
  l.map Effect.result

def costs (p : Bank m i K) (s : Setup m i K) (l : List (Effect m i K)) :=
  l.map (fun r => sum p s r.trace)

def trace (l : List (Effect m i K)) : Trace m i K :=
  l.flatMap Effect.trace

def stream (p : Bank m i K) (s : Setup m i K) (q : List (Roster.Word m i K)) :=
  q.map (executeWord p s)

theorem sum_trace (p : Bank m i K) (s : Setup m i K) (l : List (Effect m i K)) :
    sum p s (trace l) = (costs p s l).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change sum p s (e.trace ++ trace l) = sum p s e.trace + (costs p s l).sum
    rw [sum_append,ih]

theorem stream_exact (p : Bank m i K) (s : Setup m i K) (q : List (Roster.Word m i K)) :
    responses (stream p s q) = (q.map (Roster.read p s.original)).map Movement.observe ∧
    costs p s (stream p s q) = (q.map (Roster.read p s.original)).map Token.ticks := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | cons w q ih =>
    obtain ⟨a,c⟩ := word_paid p s w
    obtain ⟨b,d⟩ := ih
    exact ⟨congrArg₂ List.cons a b,congrArg₂ List.cons c d⟩

end
end FastLDMI.ServiceSteps
