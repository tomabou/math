import FastLDMI.ServiceFees.Decode

/-! # One fixed computation for both the result and price of each named call -/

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

abbrev Evaluation := Σ A : Type, MM.Result A

def pulseResult (v : Pulse A) : Evaluation :=
  ⟨A,⟨v.val,v.time⟩⟩

def planResult {n : ℕ} (c : Audit.DemandTrace.Device T I K n) :=
  pulseResult c.rig.plan

theorem planCost {n : ℕ} (c : Audit.DemandTrace.Device T I K n) :
    Audit.DemandTrace.ticks c .plan = (planResult c).2.cost := rfl

def runNamed (p : Bank m i K) (s : Setup m i K) : Named m i K → Evaluation
  | .boundary w => pulseResult (Boundary.run p w)
  | .marked w => pulseResult (Audit.MarkedTrace.perform s.controller w)
  | .moving w => ⟨_,Movement.perform w⟩
  | .preset => pulseResult (Global.Spiral.preset s.hw.threshold s.N m i s.data.M)
  | .procedure w => pulseResult (work s w).2
  | .plan => planResult s.device
  | .form j X A z g => pulseResult (Platter.Concrete.form s.device.settings j X A z g)
  | .routine v H a => pulseResult (Audit.DemandTrace.dispatch s.device v H a)

def namedCost (p : Bank m i K) (s : Setup m i K) (k : Named m i K) :=
  (runNamed p s k).2.cost

def rate (p : Bank m i K) (s : Setup m i K) : Action m i K → ℕ
  | .inl _ => 1
  | .inr k => namedCost p s k

theorem runNamed_plan (p : Bank m i K) (s : Setup m i K) :
    runNamed p s .plan = planResult s.device := rfl

theorem inr_rate (p : Bank m i K) (s : Setup m i K) (w : Named m i K) :
    rate p s (.inr w) = (runNamed p s w).2.cost := rfl

theorem rate_plan (p : Bank m i K) (s : Setup m i K) :
    rate p s (.inr .plan) = (planResult s.device).2.cost :=
  (inr_rate p s .plan).trans (congrArg (fun e : Evaluation => e.2.cost) (runNamed_plan p s))

theorem price_entry_plan (p : Bank m i K) (s : Setup m i K) :
    price p s (toFine (.inr .plan)) = Audit.DemandTrace.ticks s.device .plan := rfl

theorem price_plan (p : Bank m i K) (s : Setup m i K) :
    price p s (toFine (.inr .plan)) = rate p s (.inr .plan) :=
  (price_entry_plan p s).trans ((planCost s.device).trans (rate_plan p s).symm)

theorem equal_rate (p : Bank m i K) (s : Setup m i K) (t : Action m i K) :
    price p s (toFine t) = rate p s t := by
  cases t with
  | inl v => cases v <;> rfl
  | inr v =>
    cases v with
    | plan => exact price_plan p s
    | _ => rfl

theorem route_rate (p : Bank m i K) (s : Setup m i K) (v : Fine m i K) :
    rate p s (route v) = price p s v := by
  rw [← equal_rate,toFine_route]

theorem named_positive (h : Boundary.Ready p) (s : Setup m i K) (k : Named m i K) :
    0 < (runNamed p s k).2.cost :=
  (price_positive h s _).trans_eq (equal_rate p s (.inr k))

end
end FastLDMI.ServiceSteps
