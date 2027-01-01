import FastLDMI.ServiceSteps.FineResult

/-! # Eliminating the two demand opcodes from the whole instruction list -/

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

def enterService (s : Setup m i K) :
    (z : Listing.Label i) → Roster.Operand (m:=m) (K:=K) z → ResultBlock m i K
  | .batch α, a => enterBatch s α a
  | z, a => retained s (dispatch s z a)

def enterWord (p : Bank m i K) (s : Setup m i K) :
    Roster.Word m i K → ResultBlock m i K
  | .service z a => enterService s z a
  | w => retained s (executeWord p s w)

theorem enter_eq (p : Bank m i K) (s : Setup m i K) (w : Roster.Word m i K) :
    enterWord p s w = retained s (executeWord p s w) := by
  cases w with
  | service z a =>
    cases z with
    | batch α => exact batch_eq s α a
    | _ => rfl
  | _ => rfl

def enterAll (p : Bank m i K) (s : Setup m i K) (q : List (Roster.Word m i K)) :=
  q.map (enterWord p s)

def code (l : List (ResultBlock m i K)) := l.flatMap ResultBlock.code

theorem enter_all (p : Bank m i K) (s : Setup m i K) (w : List (Roster.Word m i K)) :
    (enterAll p s w).map ResultBlock.answer = responses (stream p s w) ∧
    code (enterAll p s w) = lower s (trace (stream p s w)) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨u,v⟩ := ih
    change (enterWord p s a).answer :: (enterAll p s w).map ResultBlock.answer =
      (executeWord p s a).result :: responses (stream p s w) ∧
      (enterWord p s a).code ++ code (enterAll p s w) =
      lower s ((executeWord p s a).trace ++ trace (stream p s w))
    rw [u,v,enter_eq]
    exact ⟨rfl,List.flatMap_append.symm⟩

end
end FastLDMI.ServiceSteps
