import FastLDMI.Movement.Bounded
import FastLDMI.MarkedAudit

/-! # Installing each component from the fixed table and its public setup -/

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

/-- These are precisely the parameters of Movement.table, before
specialization to a field and the selected dimensions in the main theorem. -/
structure Setup (m i : ℕ) (K : Type) [Field K] [DecidableEq K] where
  hw : Hardware
  valid : hw.Valid
  program : Program
  N : ℕ
  u : ℕ
  data : Global.Label m i
  geometry : Geometry m i N u data
  margin : Margin.Settings
  src : Finder.Tied.Source K

namespace Setup
variable (s : Setup m i K)

def original : Roster.Action m i K :=
  Movement.table s.valid s.program s.geometry s.margin s.src

def ctrl : Pulse (Controls s.hw.threshold s.N m i s.data.M) :=
  stamp s.hw.threshold s.N m i s.data.M

def rig : Cache.Rig T I K s.ctrl.val.slots :=
  resize s.ctrl.val.slots_ok (s.hw.raw K s.geometry s.ctrl.val)

def find : Found → Pulse Reply :=
  Platter.Concrete.search (s.hw.plan m i s.N s.ctrl.val.useTies s.src)
    (ordinal _) (ordinal _) s.valid.functional s.ctrl.val.width

def controller : Marked.Controller T I K :=
  let t : Marked.Handler T I K :=
    Summit.handler s.hw.kernels (Global.both m i) s.data.M s.ctrl.val.maxDepth s.geometry.size.pos
  Global.Concrete.strip
    (Marked.control s.hw.kernels t (s.rig.side (Platter.procedure s.find)))

def bank : Bank m i K :=
  ClosedPricing.build s.program.matrices s.program.degree s.geometry s.margin
    (s.hw.equipment s.valid s.geometry s.src)

def seed : T := Global.terminal s.geometry.vertex_pos i

end Setup

end
end FastLDMI.ServiceSteps
