import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Notation
import FastLDMI.Execution.Boundary.Page

/-! # Page descriptors, leaf readback and horizon arguments -/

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

def page (a : Source m i K Γ (Mat V K))
    (b : Source m i K Γ (I → ℤ))
    (g : Source m i K Γ (SiteGrid T I W))
    (x : Source m i K Γ (Mem))
    (z : Source m i K Γ (Option Zone))
    (e : Source m i K Γ (Option (Extra T I K)))
    (u : Source m i K Γ (Option (W → ℕ))) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.collect a)) <|  -- a0
  .bind (.read (.collect (.old b))) <|  -- b0
  .bind (.read (.collect (.back2 g))) <|  -- g0
  .bind (.read (.collect (.back3 x))) <|  -- x0
  .bind (.read (.collect (.back4 z))) <|  -- z0
  .bind (.read (.collect (.back5 e))) <|  -- e0
  .bind (.read (.collect (.back6 u))) <|  -- u0
  .seal (.page (.back6 .last) (.back5 .last) (.back4 .last) (.back3 .last) (.back2 .last) (.old .last) .last)

theorem page_eq (p : Bank m i K) (ρ : Γ)
    (a : Source m i K Γ (Mat V K)) (b : Source m i K Γ (I → ℤ)) (g : Source m i K Γ (SiteGrid T I W)) (x : Source m i K Γ (Mem)) (z : Source m i K Γ (Option Zone)) (e : Source m i K Γ (Option (Extra T I K))) (u : Source m i K Γ (Option (W → ℕ))) :
    Plan.eval p (page a b g x z e u) ρ =
      Boundary.commit p (Runtime.mk (a.val p ρ) (b.val p ρ) (g.val p ρ)
        (x.val p ρ) (z.val p ρ) (e.val p ρ) (u.val p ρ)) := by
  rfl

def commit (r : Source m i K Γ (Pg)) :
    Plan m i K Γ (Pg) :=
  page (.field .seed r) (.field .digits r) (.field .grid r) (.field .mem r) (.field .phase r) (.field .extra r) (.field .scratch r)

theorem commit_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) :
    Plan.eval p (commit r) ρ =
      Boundary.commit p (r.val p ρ) := by
  rfl

def forest (r : Source m i K Γ (Pg)) :
    Plan m i K Γ (TreeStore) :=
  .bind (.read (.collect (.field .mem r))) <|  -- x
  .bind (.read (.collect (.field .snap .last))) <|  -- y
  .read (.collect (.field .tree .last))

theorem forest_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) :
    Plan.eval p (forest r) ρ =
      Boundary.forest p (r.val p ρ) := by
  rfl

def bits (r : Source m i K Γ (Pg)) :
    Plan m i K Γ (I → Bool) :=
  .bind (.read (.collect (.field .mem r))) <|  -- x
  .bind (.read (.collect (.field .snap .last))) <|  -- y
  .bind (.read (.collect (.field .saved .last))) <|  -- z
  .bind (.read (.collect (.field .chosen .last))) <|  -- o
  .right <|
    .read (.maskDigit (.old .last) .last)

theorem bits_eq (p : Bank m i K) (ρ : Γ)
    (r : Source m i K Γ (Pg)) :
    Plan.eval p (bits r) ρ =
      Boundary.bits p (r.val p ρ) := by
  rfl

def arguments (j : Source m i K Γ (ℕ)) :
    Plan m i K Γ (ℕ × ℕ × ℕ × ℕ) :=
  .bind (.read (.pair .cut j)) <|  -- a
  .bind (.read (.pair .boundM .last)) <|  -- b
  .read (.pair .dim .last)

theorem arguments_eq (p : Bank m i K) (ρ : Γ)
    (j : Source m i K Γ (ℕ)) :
    Plan.eval p (arguments j) ρ =
      Boundary.arguments p (j.val p ρ) := by
  rfl

end
end FastLDMI.Locals
