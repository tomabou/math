import FastLDMI.Execution.Locals.Source

/-! # Referring to the same variable under several binders

The suffix counts later binders. These abbreviations denote paths
in a syntax tree. Their interpreter projects the corresponding
variable from the tuple of already computed values. -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

namespace Source

abbrev back2 {B1 B2 : Type} (a : Source m i K Γ A) :
    Source m i K ((Γ × B1) × B2) A :=
  .old (old a)

abbrev back3 {B1 B2 B3 : Type} (a : Source m i K Γ A) :
    Source m i K (((Γ × B1) × B2) × B3) A :=
  .old (back2 a)

abbrev back4 {B1 B2 B3 B4 : Type} (a : Source m i K Γ A) :
    Source m i K ((((Γ × B1) × B2) × B3) × B4) A :=
  .old (back3 a)

abbrev back5 {B1 B2 B3 B4 B5 : Type} (a : Source m i K Γ A) :
    Source m i K (((((Γ × B1) × B2) × B3) × B4) × B5) A :=
  .old (back4 a)

abbrev back6 {B1 B2 B3 B4 B5 B6 : Type} (a : Source m i K Γ A) :
    Source m i K ((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) A :=
  .old (back5 a)

abbrev back7 {B1 B2 B3 B4 B5 B6 B7 : Type} (a : Source m i K Γ A) :
    Source m i K (((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) A :=
  .old (back6 a)

abbrev back8 {B1 B2 B3 B4 B5 B6 B7 B8 : Type} (a : Source m i K Γ A) :
    Source m i K ((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) A :=
  .old (back7 a)

abbrev back9 {B1 B2 B3 B4 B5 B6 B7 B8 B9 : Type} (a : Source m i K Γ A) :
    Source m i K (((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) A :=
  .old (back8 a)

abbrev back10 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 : Type} (a : Source m i K Γ A) :
    Source m i K ((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) A :=
  .old (back9 a)

abbrev back11 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 : Type} (a : Source m i K Γ A) :
    Source m i K (((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) × B11) A :=
  .old (back10 a)

abbrev back12 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 : Type} (a : Source m i K Γ A) :
    Source m i K ((((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) × B11) × B12) A :=
  .old (back11 a)

abbrev back13 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 : Type} (a : Source m i K Γ A) :
    Source m i K (((((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) × B11) × B12) × B13) A :=
  .old (back12 a)

abbrev back14 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 : Type} (a : Source m i K Γ A) :
    Source m i K ((((((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) × B11) × B12) × B13) × B14) A :=
  .old (back13 a)

abbrev back15 {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 : Type} (a : Source m i K Γ A) :
    Source m i K (((((((((((((((Γ × B1) × B2) × B3) × B4) × B5) × B6) × B7) × B8) × B9) × B10) × B11) × B12) × B13) × B14) × B15) A :=
  .old (back14 a)

end Source

end
end FastLDMI.Locals
