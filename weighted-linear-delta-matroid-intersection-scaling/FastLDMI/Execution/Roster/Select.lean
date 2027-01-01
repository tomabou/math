import FastLDMI.Execution.Roster.Install

/-! # Specialization to the integer algorithm before any matrix entries are read -/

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

open Reduction.Physical Audit.ListingErase

abbrev Services (n x y : ℕ) (K : Type) :=
  Action (rows (labels n x y)) (labels n x y) K

abbrev Symbol (n x y : ℕ) (K : Type) :=
  Word (rows (labels n x y)) (labels n x y) K

abbrev Transcript (n x y : ℕ) (K : Type) := List (Symbol n x y K)

def select {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Services n x y K :=
  table v (g.program v) (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out (lowerSource v K (size (labels n x y)))

theorem exact_select {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Matches (Book.selected v K n x y) (select v K n x y) :=
  installed (K:=K) v (g.program v) (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out

def action (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Services n x y K :=
  select a.property K n x y

theorem exact_action (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Matches (clockBook a K n x y) (action a K n x y) := by
  rw [clockBook_eq]
  exact exact_select a.property K n x y

end
end FastLDMI.Roster
