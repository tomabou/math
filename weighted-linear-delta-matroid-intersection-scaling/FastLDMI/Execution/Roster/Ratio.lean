import FastLDMI.Execution.Roster.Unique

/-! # A uniform bound on the number of controls per service phase -/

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

def loadFactor (D : ℕ) := 50 + 5*D

theorem Fits.ratio {z : Listing.Label i} {D c : ℕ} {u : List Phase}
    (h : Fits D z u c) : c ≤ loadFactor D * u.length := by
  cases z with
  | prepare _ =>
    obtain ⟨k,e,_,t⟩ := h
    have a : u.length = (k+1)+2 := by
      rw [e,pageRun]
      simp only [List.length_append,List.length_cons,List.length_replicate,List.length_nil]
    rw [a,Nat.mul_add,loadFactor]
    rw [checkBound_eq,show 21 + (29 + 5*D) = 50 + 5*D by omega] at t
    omega
  | batch _ =>
    obtain ⟨k,e,_,t⟩ := h
    rw [e,List.length_cons,rounds_length,loadFactor,Nat.add_mul]
    omega
  | _ =>
    rw [h.1,h.2,loadFactor]
    simp only [List.length_cons,List.length_nil,Nat.add_zero,Nat.mul_one]
    omega

def countPhases (q : List (Word m i K)) := (q.filterMap classify).length
def countControls (q : List (Word m i K)) := (q.map controlFee).sum
def pay (f : Action m i K) (q : List (Word m i K)) := (q.map (slotFee f)).sum

theorem phases_add (l q : List (Word m i K)) :
    countPhases (l ++ q) = countPhases l + countPhases q := by
  rw [countPhases,List.filterMap_append,List.length_append]; rfl

theorem controls_add (l q : List (Word m i K)) :
    countControls (l ++ q) = countControls l + countControls q := by
  rw [countControls,List.map_append,List.sum_append]; rfl

theorem pay_add (f : Action m i K) (l q : List (Word m i K)) :
    pay f (l ++ q) = pay f l + pay f q := by
  rw [pay,List.map_append,List.sum_append]; rfl

end
end FastLDMI.Roster
