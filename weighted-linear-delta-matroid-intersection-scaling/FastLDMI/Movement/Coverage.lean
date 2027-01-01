import FastLDMI.Movement.Table

/-! # All service labels, for every possible argument -/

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

theorem coverage (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    Coverage (table v P h cfg src) (Roster.table v P h cfg src) := by
  intro z x
  simp only [table,Roster.table,ClosedPricing.controller_eq]
  cases z with
  | harvest | rebuild | watch _ | batch _ | prepare _ => exact self _
  | sizes =>
    apply same
    simp only [assess_eq]
  | individual =>
    apply same
    simp only [ClosedCapsule.quote_eq]
  | trial _ =>
    have t := quoteAll_fits (ordinal m) (ordinal i) (ordinal (Numeric.Entry.Code.width m i))
      (Global.both m i) g.kernels.menu x
    exact compatible t.1 t.2
  | advance =>
    apply same
    simp only [ClosedCapsule.onFin_eq,ordinal]
  | high =>
    apply same
    simp only [high_eq]
  | low _ =>
    have t := raiseAll_fits (ordinal m) (ordinal (Numeric.Entry.Code.width m i))
      (Global.both m i) (Global.terminal h.vertex_pos i) g.kernels.menu x
    exact compatible t.1 t.2

end
end FastLDMI.Movement
