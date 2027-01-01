import FastLDMI.Movement.Chosen
import FastLDMI.HarvestAudit

/-! # Recovering the entire harvest from its single-cell operations -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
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

open Tier.Emit
variable {g : Hardware}

theorem harvest_table (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    HarvestPaid (table v P h cfg src) :=
  fun X => ⟨rfl,Audit.HarvestTrace.run_exact (Global.both m i) (ordinal i) m X⟩

theorem harvest_action (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : HarvestPaid (action a K n x y) := by
  unfold action install
  apply harvest_table

end
end FastLDMI.Movement
