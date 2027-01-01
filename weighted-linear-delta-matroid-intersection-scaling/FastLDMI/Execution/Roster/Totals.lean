import FastLDMI.Execution.Roster.Census

/-! # Exact three-way decomposition of the executed fees -/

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

/-- Outside of a service, the controller pays for a basic step
or for executing the specified boundary method. -/
def otherFee (p : Bank m i K) : Word m i K → ℕ
  | .outer _ | .line (.unit _) => 1
  | .line (.method k) => (Boundary.run p k).time
  | _ => 0

def ordinary (p : Bank m i K) (q : List (Word m i K)) := (q.map (otherFee p)).sum

theorem single_fee (p : Bank m i K) (f : Action m i K) (w : Word m i K) :
    fee p f w = otherFee p w + controlFee w + slotFee f w := by
  cases w with
  | line x => cases x <;> rfl
  | service z x => exact (Nat.zero_add _).symm
  | _ => rfl

theorem total_fee (p : Bank m i K) (f : Action m i K) (q : List (Word m i K)) :
    spend p f q = ordinary p q + countControls q + pay f q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have x := single_fee p f a
    simp only [spend,ordinary,countControls,pay,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem phase_floor {f : Action m i K} (q : List (Word m i K))
    (e : ∀ w ∈ q, 0 < fee p f w) : countPhases q ≤ pay f q := by
  induction q with
  | nil => exact Nat.le_refl _
  | cons w q ih =>
    have g := ih (fun x h => e x (List.mem_cons_of_mem _ h))
    have y := e w List.mem_cons_self
    cases w with
    | service z a =>
      change countPhases q + 1 ≤ fee p f (.service z a) + pay f q
      omega
    | _ =>
      change countPhases q ≤ 0 + pay f q
      exact g.trans_eq (Nat.zero_add _).symm

end
end FastLDMI.Roster
