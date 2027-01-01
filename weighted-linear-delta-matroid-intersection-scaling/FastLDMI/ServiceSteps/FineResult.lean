import FastLDMI.ServiceSteps.FineCost

/-! # Reading the two answers from the finer search execution -/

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

structure ResultBlock (m i : ℕ) (K : Type) where
  answer : Movement.Observation
  code : List (Fine m i K)

def retained (s : Setup m i K) (f : Effect m i K) : ResultBlock m i K :=
  ⟨f.result,lower s f.trace⟩

def entered (r : Audit.DemandTrace.Run T I K A) : ResultBlock m i K :=
  ⟨.value ⟨A,r.value⟩,r.path.map Fine.entry⟩

def enterDemand (s : Setup m i K) (α : I → ℤ) : DemandT → ResultBlock m i K
  | .prepare q => entered (Audit.DemandTrace.prepare s.device q)
  | .solve x => entered (Audit.DemandTrace.solve s.device x)
  | w => retained s (demand s α w)

theorem demand_eq (s : Setup m i K) (α : I → ℤ) (a : DemandT) :
    enterDemand s α a = retained s (demand s α a) := by
  cases a with
  | prepare q =>
    simp only [enterDemand,entered,retained,demand,execute,lower,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,unwrap]
    rw [(prepared s q).1]
    rfl
  | solve x =>
    simp only [enterDemand,entered,retained,demand,execute,lower,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,unwrap]
    rw [(searched s x).1]
    rfl
  | _ => rfl

def enterBatch (s : Setup m i K) (α : I → ℤ) : Option DemandT → ResultBlock m i K
  | some x => enterDemand s α x
  | none => retained s (header s)

theorem batch_eq (s : Setup m i K) (α : I → ℤ) (u : Option DemandT) :
    enterBatch s α u = retained s (batch s α u) := by
  cases u with
  | some x => exact demand_eq s α x
  | none => rfl

end
end FastLDMI.ServiceSteps
