import FastLDMI.Execution.Locals.Page
import FastLDMI.Execution.Locals.Select
import FastLDMI.Execution.Boundary.Reset

/-! # Memory reset, input selection and upper-level writes -/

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
variable [Field K] [DecidableEq K]

def reset (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mem) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .price (.old x)))) <|  -- b
  .bind (.read (.collect (.field .marks (.back2 x)))) <|  -- h
  .bind (.read (.collect (.field .snap (.back3 x)))) <|  -- f
  .bind (renew (.old .last)) <|  -- y
  .seal (.memory (.back4 .last) (.back3 .last) .last (.old .last))

theorem reset_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) :
    Plan.eval p (reset x) ρ =
      Boundary.reset p (x.val p ρ) := by
  rfl

def blank (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mem) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .price (.old x)))) <|  -- b
  .bind (.read (.collect (.field .marks (.back2 x)))) <|  -- marks
  .bind (.read (.collect (.field .snap (.back3 x)))) <|  -- t
  .bind (.read (.collect (.field .saved .last))) <|  -- y
  .bind (.seal .empty) <|  -- q
  .bind (.read (.collect (.field .tree (.back2 .last)))) <|  -- u
  .bind (.seal (.snapshot (.back2 .last) (.old .last) .last)) <|  -- f
  .seal (.memory (.back7 .last) (.back6 .last) (.back5 .last) .last)

theorem blank_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) :
    Plan.eval p (blank x) ρ =
      Boundary.blank p (x.val p ρ) := by
  rfl

def prepareBuild (x : Source m i K Γ (Mem)) (a : Source m i K Γ (Mat V K)) :
    Plan m i K Γ (TreeStore × Mat V K) :=
  .bind (.read (.collect (.field .snap x))) <|  -- s
  .bind (.read (.collect (.field .tree .last))) <|  -- t
  .read (.pair .last (.back2 a))

theorem prepareBuild_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) (a : Source m i K Γ (Mat V K)) :
    Plan.eval p (prepareBuild x a) ρ =
      Boundary.prepareBuild p (x.val p ρ) (a.val p ρ) := by
  rfl

def start (r : Source m i K Γ (Pg)) (z : Source m i K Γ (Zone)) (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.present z)) <|  -- b
  page (.field .seed (.old r)) (.field .digits (.old r)) (.field .grid (.old r)) (.old x) .last (.field .extra (.old r)) (.field .scratch (.old r))

theorem start_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (z : Source m i K Γ (Zone)) (x : Source m i K Γ (Mem)) :
    Plan.eval p (start r z x) ρ =
      Boundary.start p (r.val p ρ) (z.val p ρ) (x.val p ρ) := by
  rfl

def upper (r : Source m i K Γ (Pg))
    (z : Source m i K Γ (Zone))
    (x : Source m i K Γ (Mem))
    (a : Source m i K Γ (Mat V K))
    (j : Source m i K Γ (Square T I K × Cargo T I K)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.left j)) <|  -- g
  .bind (.read (.right (.old j))) <|  -- c
  .bind (.read (.present (.back2 z))) <|  -- t
  .bind (.read (.pair (.back2 .last) (.back3 a))) <|  -- s
  .bind (.read (.pair .last (.back2 .last))) <|  -- h
  .bind (.read (.present .last)) <|  -- e
  page (.field .seed (.back6 r)) (.field .digits (.back6 r)) (.field .grid (.back6 r)) (.back6 x) (.back3 .last) .last (.field .scratch (.back6 r))

theorem upper_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (z : Source m i K Γ (Zone)) (x : Source m i K Γ (Mem)) (a : Source m i K Γ (Mat V K)) (j : Source m i K Γ (Square T I K × Cargo T I K)) :
    Plan.eval p (upper r z x a j) ρ =
      Boundary.upper p (r.val p ρ) (z.val p ρ) (x.val p ρ) (a.val p ρ) (j.val p ρ) := by
  rfl

end
end FastLDMI.Locals
