import FastLDMI.Gate.Selection
import FastLDMI.Gate.Command
import FastLDMI.Gate.Demand.Main
import FastLDMI.ServiceSteps.Setup

/-! # Entering the restricted call on the control values actually computed -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 650000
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


local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Pg" => Raw.Page m i K
local notation "Rq" => Request T W
local notation "Pkt" => Packet T I K

variable (s : ServiceSteps.Setup m i K)

def originalBank : Bank m i K :=
  s.program.controller s.geometry s.margin (s.hw.equipment s.valid s.geometry s.src)

def guardedBank : Bank m i K :=
  s.program.controller s.geometry s.margin (backed s.hw s.valid s.geometry s.src)

def mounted : Book (originalBank s) :=
  Book.mounted s.valid s.program s.geometry s.margin s.src

def terminals : Roster.Action m i K :=
  Roster.table s.valid s.program s.geometry s.margin s.src

theorem tableMatch : Roster.Matches (mounted s) (terminals s) :=
  Roster.mounted s.valid s.program s.geometry s.margin s.src

def allowed : Found → Prop :=
  permitted s.hw m i s.N s.ctrl.val.useTies s.src s.ctrl.val.width

def session (α : I → ℤ) :=
  Upper.search s.controller s.rig s.find α

def legal (α : I → ℤ) (x : Pkt) : Prop :=
  ∀ y l, (Listing.Demand.body (session s α) s.data).run x y l →
    ∀ arg, Listing.Command.feed (Listing.Demand.Arg.solve arg) ∈ l → allowed s arg

theorem selected_batch (α : I → ℤ) (x y : Pkt) (t : ℕ)
    (r : (guardedBank s).high.batch α x y t) :
    (originalBank s).high.batch α x y t ∧ legal s α x := by
  obtain ⟨k,d,e⟩ := r
  have b := Demand.batch s.controller s.rig s.find (allowed s) α s.data rfl
    (x:=x) (y:=y) (t:=k) d
  exact ⟨⟨k,b.1,e⟩,b.2⟩

theorem subbank : narrower (guardedBank s) (originalBank s) :=
  ⟨rfl,fun α x y t r => (selected_batch s α x y t r).1⟩

theorem legal_request {α : I → ℤ} {x : Pkt} (h : accepted (guardedBank s) α x) :
    legal s α x := by
  obtain ⟨y,t,r⟩ := h
  exact (selected_batch s α x y t r).2

end
end FastLDMI.Gate
