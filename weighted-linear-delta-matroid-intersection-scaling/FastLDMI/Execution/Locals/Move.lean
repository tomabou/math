import FastLDMI.Execution.Locals.Page
import FastLDMI.Execution.Locals.Tables
import FastLDMI.Execution.Boundary.Write

/-! # Moving and lifting with exactly one selected bank and the actual update -/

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

def moveMemory (x : Source m i K Γ (Mem))
    (d : Source m i K Γ (T → ℤ))
    (u : Source m i K Γ (TreeStore))
    (keep : Source m i K Γ (Bool)) :
    Plan m i K Γ (Mem) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .price (.old x)))) <|  -- b
  .bind (.read (.collect (.field .marks (.back2 x)))) <|  -- marks
  .bind (.read (.collect (.field .snap (.back3 x)))) <|  -- s
  .bind (.read (.collect (.field .saved .last))) <|  -- y
  .bind (.choose (.back5 keep)
    (
      .read (.collect (.field .bank (.old .last))))
    (
      .seal .empty)) <|  -- z
  .bind (.seal (.snapshot (.old .last) .last (.back6 u))) <|  -- f
  .bind (sumPrices (.back5 .last) (.back7 d)) <|  -- q
  .seal (.memory (.back7 .last) .last (.back5 .last) (.old .last))

theorem moveMemory_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) (d : Source m i K Γ (T → ℤ)) (u : Source m i K Γ (TreeStore)) (keep : Source m i K Γ (Bool)) :
    Plan.eval p (moveMemory x d u keep) ρ =
      Boundary.moveMemory p (x.val p ρ) (d.val p ρ) (u.val p ρ) (keep.val p ρ) := by
  rfl

def move (r : Source m i K Γ (Pg))
    (d : Source m i K Γ (T → ℤ))
    (keep : Source m i K Γ (Bool))
    (j : Source m i K Γ (Moved T I K W)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.left j)) <|  -- u
  .bind (.read (.right (.old j))) <|  -- g
  .bind (moveMemory (.field .mem (.back2 r)) (.back2 d) (.old .last) (.back2 keep)) <|  -- x
  page (.field .seed (.back3 r)) (.field .digits (.back3 r)) (.old .last) .last (.field .phase (.back3 r)) (.field .extra (.back3 r)) (.field .scratch (.back3 r))

theorem move_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (d : Source m i K Γ (T → ℤ)) (keep : Source m i K Γ (Bool)) (j : Source m i K Γ (Moved T I K W)) :
    Plan.eval p (move r d keep j) ρ =
      Boundary.move p (r.val p ρ) (d.val p ρ) (keep.val p ρ) (j.val p ρ) := by
  rfl

def answer (r : Source m i K Γ (Pg)) (w : Source m i K Γ (W → ℕ)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.present w)) <|  -- y
  page (.field .seed (.old r)) (.field .digits (.old r)) (.field .grid (.old r)) (.field .mem (.old r)) (.field .phase (.old r)) (.field .extra (.old r)) .last

theorem answer_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (w : Source m i K Γ (W → ℕ)) :
    Plan.eval p (answer r w) ρ =
      Boundary.answer p (r.val p ρ) (w.val p ρ) := by
  rfl

def report (r : Source m i K Γ (Pg)) (g : Source m i K Γ (Packet T I K)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.left g)) <|  -- x
  .bind (.read (.right (.old g))) <|  -- e
  .bind (.read (.present .last)) <|  -- y
  page (.field .seed (.back3 r)) (.field .digits (.back3 r)) (.field .grid (.back3 r)) (.back2 .last) (.field .phase (.back3 r)) .last (.field .scratch (.back3 r))

theorem report_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (g : Source m i K Γ (Packet T I K)) :
    Plan.eval p (report r g) ρ =
      Boundary.report p (r.val p ρ) (g.val p ρ) := by
  rfl

def lift (r : Source m i K Γ (Pg))
    (d : Source m i K Γ (T → ℤ))
    (e : Source m i K Γ (Extra T I K))
    (j : Source m i K Γ (Moved T I K W × Square T I K)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.left j)) <|  -- h
  .bind (.read (.right (.old j))) <|  -- a
  .bind (.read (.left (.old .last))) <|  -- u
  .bind (.read (.right (.back2 .last))) <|  -- g
  .bind (moveMemory (.field .mem (.back4 r)) (.back4 d) (.old .last) .off) <|  -- x
  .bind (.read (.collect (.field .mem (.back5 r)))) <|  -- b
  .bind (.read (.collect (.field .active .last))) <|  -- l
  .bind (.read (.right (.back7 e))) <|  -- w
  .bind (.read (.left (.back8 e))) <|  -- z
  .bind (.read (.right .last)) <|  -- mt
  .bind (.invoke (.update (.back3 .last) (.back7 .last) (.back2 .last))) <|  -- c
  .bind (.read (.pair (.back9 .last) (.old .last))) <|  -- v
  .bind (.read (.pair .last (.old .last))) <|  -- y
  .bind (.read (.present .last)) <|  -- t
  page (.field .seed (.back14 r)) (.field .digits (.back14 r)) (.back10 .last) (.back9 .last) (.field .phase (.back14 r)) .last (.field .scratch (.back14 r))

theorem lift_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) (d : Source m i K Γ (T → ℤ)) (e : Source m i K Γ (Extra T I K)) (j : Source m i K Γ (Moved T I K W × Square T I K)) :
    Plan.eval p (lift r d e j) ρ =
      Boundary.lift p (r.val p ρ) (d.val p ρ) (e.val p ρ) (j.val p ρ) := by
  rfl

end
end FastLDMI.Locals
