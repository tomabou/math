import FastLDMI.Execution.Roster.Inspect
import FastLDMI.Execution.Roster.Fits
import FastLDMI.Execution.Roster.Cuts

/-! # Control and computation costs in the observable stream -/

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

def classify : Word m i K → Option Phase
  | .service z x => some (phase z x)
  | _ => none

def slotFee (f : Action m i K) : Word m i K → ℕ
  | .service z x => (f z x).2.time
  | _ => 0

def controlFee : Word m i K → ℕ
  | .control _ => 1
  | _ => 0

def owned (z : Listing.Label i) : Word m i K → Prop
  | .control _ => True
  | .service y _ => y = z
  | _ => False

def Complete (D : ℕ) (z : Listing.Label i) (v : List (Word m i K)) : Prop :=
  (∀ w ∈ v, owned z w) ∧
  Fits D z (v.filterMap classify) (v.map controlFee).sum

theorem total_of_owned {z : Listing.Label i} (p : Bank m i K) (f : Action m i K)
    (v : List (Word m i K)) (h : ∀ w ∈ v, owned z w) :
    spend p f v = (v.map controlFee).sum + (v.map (slotFee f)).sum := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have hx : fee p f x = controlFee x + slotFee f x := by
      have s := h x List.mem_cons_self
      cases x with
      | service y a => exact (Nat.zero_add _).symm
      | control => rfl
      | _ => exact False.elim s
    have he := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [spend,List.map_cons,List.sum_cons] at he ⊢
    omega

end
end FastLDMI.Roster
