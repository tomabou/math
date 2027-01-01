import FastLDMI.ServiceFees.Language

/-! # The split and recombination preserve every operand -/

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

def toFine : Action m i K → Fine m i K
  | .inl (.outer v) => .keep (.outer v)
  | .inl (.localStep v) => .keep (.localStep v)
  | .inl (.control v) => .keep (.control v)
  | .inl (.scalar v) => .keep (.scalar v)
  | .inr (.boundary v) => .keep (.boundary v)
  | .inl (.marked v) => .keep (.marked (.step v))
  | .inr (.marked v) => .keep (.marked (.call v))
  | .inl (.moving v) => .keep (.moving (.step v))
  | .inr (.moving v) => .keep (.moving (.call v))
  | .inr .preset => .keep .preset
  | .inr (.procedure v) => .keep (.procedure v)
  | .inl (.entry v) => .entry (.scalar v)
  | .inr .plan => .entry .plan
  | .inr (.form j X A z g) => .entry (.form j X A z g)
  | .inr (.routine v H a) => .entry (.routine v H a)

omit [Field K] [DecidableEq K] in
theorem toFine_route (v : Fine m i K) : toFine (route v) = v := by
  cases v with
  | keep w =>
    cases w with
    | marked x => cases x <;> rfl
    | moving x => cases x <;> rfl
    | _ => rfl
  | entry x => cases x <;> rfl

omit [Field K] [DecidableEq K] in
theorem route_toFine (v : Action m i K) : route (toFine v) = v := by
  cases v with
  | inl x => cases x <;> rfl
  | inr x => cases x <;> rfl

def language (m i : ℕ) (K : Type) : Fine m i K ≃ Action m i K :=
  ⟨route,toFine,toFine_route,route_toFine⟩

end
end FastLDMI.ServiceSteps
