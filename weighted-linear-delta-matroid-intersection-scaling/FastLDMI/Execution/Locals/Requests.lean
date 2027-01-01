import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Notation
import FastLDMI.Execution.Boundary.Requests

/-! # Preparing requests from existing handles -/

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

def scene (b : Source m i K Γ (Numeric.Tree T W))
    (r : Source m i K Γ (Pg))
    (s : Source m i K Γ (Finset W)) :
    Plan m i K Γ (SceneT) :=
  .bind (.read (.collect b)) <|  -- t
  .bind (.read (.collect (.field .grid (.old r)))) <|  -- g
  .bind (.read (.collect (.field .mem (.back2 r)))) <|  -- x
  .bind (.read (.collect (.field .digits (.back3 r)))) <|  -- a
  .bind (.read (.collect (.back4 s))) <|  -- q
  .seal (.scene (.back4 .last) (.back3 .last) (.back2 .last) (.old .last) .last)

theorem scene_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (Numeric.Tree T W)) (r : Source m i K Γ (Pg)) (s : Source m i K Γ (Finset W)) :
    Plan.eval p (scene b r s) ρ =
      Boundary.scene p (b.val p ρ) (r.val p ρ) (s.val p ρ) := by
  rfl

def ask (b : Source m i K Γ (Numeric.Tree T W))
    (r : Source m i K Γ (Pg))
    (s : Source m i K Γ (Finset W))
    (f : Source m i K Γ (W → E)) :
    Plan m i K Γ (SceneT × (W → E)) :=
  .bind (scene b r s) <|  -- t
  .read (.pair .last (.old f))

theorem ask_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (Numeric.Tree T W)) (r : Source m i K Γ (Pg)) (s : Source m i K Γ (Finset W)) (f : Source m i K Γ (W → E)) :
    Plan.eval p (ask b r s f) ρ =
      Boundary.ask p (b.val p ρ) (r.val p ρ) (s.val p ρ) (f.val p ρ) := by
  rfl

def high (b : Source m i K Γ (Numeric.Tree T W))
    (r : Source m i K Γ (Pg))
    (s : Source m i K Γ (Finset W))
    (e : Source m i K Γ (Extra T I K))
    (f : Source m i K Γ (W → ℕ)) :
    Plan m i K Γ (SceneT × Square T I K × (W → ℕ)) :=
  .bind (.read (.left e)) <|  -- z
  .bind (.read (.left .last)) <|  -- g
  .bind (scene (.back2 b) (.back2 r) (.back2 s)) <|  -- t
  .bind (.read (.pair (.old .last) (.back3 f))) <|  -- y
  .read (.pair (.old .last) .last)

theorem high_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (Numeric.Tree T W)) (r : Source m i K Γ (Pg)) (s : Source m i K Γ (Finset W)) (e : Source m i K Γ (Extra T I K)) (f : Source m i K Γ (W → ℕ)) :
    Plan.eval p (high b r s e f) ρ =
      Boundary.high p (b.val p ρ) (r.val p ρ) (s.val p ρ) (e.val p ρ) (f.val p ρ) := by
  rfl

def size (b : Source m i K Γ (Numeric.Tree T W)) (r : Source m i K Γ (Pg)) :
    Plan m i K Γ (Numeric.Tree T W × Distance.MatrixD V W × Finset T) :=
  .bind (.read (.collect (.field .mem r))) <|  -- x
  .bind (.read (.collect (.field .active .last))) <|  -- s
  .bind (.read (.pair (.field .grid (.back2 r)) .last)) <|  -- y
  .read (.pair (.back3 b) .last)

theorem size_eq (p : Bank m i K) (ρ : Γ)
    (b : Source m i K Γ (Numeric.Tree T W)) (r : Source m i K Γ (Pg)) :
    Plan.eval p (size b r) ρ =
      Boundary.size p (b.val p ρ) (r.val p ρ) := by
  rfl

end
end FastLDMI.Locals
