import FastLDMI.ServiceSteps.Fine

/-! # Exact fees and elimination of the two composite opcodes -/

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

def lowered : Fine m i K → Bool
  | .keep (.procedure (.prepare _)) => false
  | .keep (.procedure (.solve _)) => false
  | _ => true

theorem fineEntry (p : Bank m i K) (s : Setup m i K)
    (l : Audit.DemandTrace.Path T I K) :
    fineCost p s (l.map Fine.entry) = Audit.DemandTrace.units s.device l ∧
    ∀ x ∈ l.map (Fine.entry (m:=m) (i:=i)), lowered x = true := by
  constructor
  · simp only [fineCost,List.map_map]
    rfl
  intro x h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem unchanged (p : Bank m i K) (s : Setup m i K) (x : Item m i K)
    (h : unwrap s x = [.keep x]) (u : lowered (.keep x) = true) :
    fineCost p s (unwrap s x) = charge p s x ∧
    ∀ y ∈ unwrap s x, lowered y = true := by
  rw [h]
  refine ⟨Nat.add_zero _,?_⟩
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact u

theorem unwrap_exact (p : Bank m i K) (s : Setup m i K) (x : Item m i K) :
    fineCost p s (unwrap s x) = charge p s x ∧
    ∀ y ∈ unwrap s x, lowered y = true := by
  cases x with
  | procedure a =>
    cases a with
    | prepare x =>
      rw [unwrap,charge,work]
      obtain ⟨k,l⟩ := fineEntry p s (Audit.DemandTrace.prepare s.device x).path
      exact ⟨k.trans (prepared s x).2,l⟩
    | solve x =>
      rw [unwrap,charge,work]
      obtain ⟨k,l⟩ := fineEntry p s (Audit.DemandTrace.solve s.device x).path
      exact ⟨k.trans (searched s x).2,l⟩
    | _ => exact unchanged p s _ rfl rfl
  | _ => exact unchanged p s _ rfl rfl

theorem lower_exact (p : Bank m i K) (s : Setup m i K) (w : Trace m i K) :
    fineCost p s (lower s w) = sum p s w ∧ ∀ y ∈ lower s w, lowered y = true := by
  constructor
  · induction w with
    | nil => rfl
    | cons x l ih =>
      have k := (unwrap_exact p s x).1
      change fineCost p s (unwrap s x ++ lower s l) = charge p s x + sum p s l
      rw [← k,← ih,fineCost,List.map_append,List.sum_append]
      rfl
  intro y h
  obtain ⟨x,_,u⟩ := List.mem_flatMap.mp h
  exact (unwrap_exact p s x).2 y u

end
end FastLDMI.ServiceSteps
