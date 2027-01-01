import FastLDMI.ServiceFees.Actions

/-! # The cache plan, input formation and deterministic search call -/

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

theorem resize_plan {b n : ℕ} (e : n = b) (c : Cache.Rig T I K n) :
    (Global.Spiral.resize e c).plan.time = c.plan.time := by
  cases e
  rfl

theorem planning (s : Setup m i K) : 0 < s.device.rig.plan.time := by
  change 0 < s.rig.plan.time
  rw [Setup.rig,resize_plan]
  simp only [Hardware.raw]
  exact link_pos _ _

theorem task_pos {A B : Type} (task : Scaling.Task A B) (d : task.Deterministic)
    (x : A) (b : B) : 0 < (Pulse.call task d x b).time :=
  Nat.add_pos_left (Nat.succ_pos 0) _

theorem device_pos {n : ℕ} (c : Audit.DemandTrace.Device T I K n)
    (h : 0 < c.rig.plan.time) (v : Audit.DemandTrace.Item T I K) :
    0 < Audit.DemandTrace.ticks c v := by
  cases v with
  | scalar => exact Nat.zero_lt_one
  | plan => exact h
  | form =>
    simp only [Audit.DemandTrace.ticks,Platter.Concrete.form]
    exact link_pos _ _
  | routine s H x =>
    exact task_pos (Audit.DemandTrace.request c s H)
      (Platter.Concrete.routine_det (K:=K) c.terms c.pairs c.settings.axis c.valid c.width s H)
      x (∅,∅,0)

theorem entry_pos (s : Setup m i K) (v : Audit.DemandTrace.Item T I K) :
    0 < Audit.DemandTrace.ticks s.device v := device_pos s.device (planning s) v

end
end FastLDMI.ServiceSteps
