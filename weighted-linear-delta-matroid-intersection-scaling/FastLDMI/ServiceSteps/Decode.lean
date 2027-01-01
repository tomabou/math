import FastLDMI.ServiceSteps.Markers

/-! # The markers are decoded from the operands of each instruction -/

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

open Roster

theorem marker_service (s : Setup m i K) (z : Listing.Label i)
    (x : Roster.Operand (m:=m) (K:=K) z) :
    markers (dispatch s z x).trace = (visible (Roster.phase z x)).toList := by
  cases z with
  | harvest => exact local_blind _
  | rebuild =>
    cases x with
    | none => exact header_visible _
    | some => exact marked_blind _
  | watch α =>
    cases x with
    | none => exact header_visible _
    | some => exact marked_blind _
  | batch α =>
    cases x with
    | none => exact header_visible _
    | some b =>
      cases b with
      | ask => exact local_blind _
      | prepare => rfl
      | ref => rfl
      | solve => rfl
      | reply => exact marked_blind _
  | prepare α => cases x <;> rfl
  | low α => exact moving_blind _
  | trial α => exact moving_blind _
  | _ => rfl

theorem marker_word (p : Bank m i K) (s : Setup m i K) (w : Roster.Word m i K) :
    markers (executeWord p s w).trace =
      ((Roster.classify w).bind visible).toList := by
  cases w with
  | service z a => exact marker_service s z a
  | line l => cases l <;> rfl
  | _ => rfl

theorem marker_stream (p : Bank m i K) (s : Setup m i K) (w : List (Roster.Word m i K)) :
    markers (trace (stream p s w)) = (w.filterMap Roster.classify).filterMap visible := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    change markers ((executeWord p s a).trace ++ trace (stream p s l)) = _
    rw [markers_append,marker_word,ih,List.filterMap_cons]
    cases Roster.classify a with
    | none => rfl
    | some q =>
      change (visible q).toList ++ _ = List.filterMap visible (q :: _)
      rw [List.filterMap_cons]
      cases visible q <;> rfl

end
end FastLDMI.ServiceSteps
