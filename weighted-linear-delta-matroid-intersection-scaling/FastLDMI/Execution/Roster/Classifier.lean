import FastLDMI.Execution.Roster.Mounted
import FastLDMI.Execution.Roster.Services

/-! # All mounted methods obey the four phase disciplines -/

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

variable {g : Hardware} (v : g.Valid)

theorem standardMount (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    Standard (Book.mounted v P h cfg src) := by
  intro z
  cases z with
  | harvest =>
    refine ⟨rfl,?_⟩
    apply decodeAtom
    exact ⟨rfl,rfl⟩
  | prepare α =>
    refine ⟨rfl,?_⟩
    apply pageService
  | batch α =>
    refine ⟨rfl,?_⟩
    apply trialService
  | rebuild | watch _ =>
    refine ⟨rfl,?_⟩
    apply stamped
    exact ⟨rfl,rfl⟩
  | _ =>
    refine ⟨rfl,?_⟩
    apply atom
    exact ⟨rfl,rfl⟩

end
end FastLDMI.Roster
