import FastLDMI.Execution.Locals.Select
import FastLDMI.Execution.Boundary.Consume

/-! # Checking the current forest and selecting one response path -/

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

def install (x : Source m i K Γ (Mem)) (j : Source m i K Γ (Finset T × Snap)) :
    Plan m i K Γ (Mem) :=
  .bind (.read (.left j)) <|  -- t
  .bind (.read (.right (.old j))) <|  -- f
  .bind (.read (.collect (.field .active (.back2 x)))) <|  -- u
  .bind (.read (.collect (.field .price (.back3 x)))) <|  -- b
  .bind (.read (.collect (.field .marks (.back4 x)))) <|  -- h
  .bind (remaining (.back2 .last) (.back4 .last)) <|  -- l
  .bind (prices (.back2 .last) (.back5 .last)) <|  -- v
  .seal (.memory (.old .last) .last (.back2 .last) (.back5 .last))

theorem install_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) (j : Source m i K Γ (Finset T × Snap)) :
    Plan.eval p (install x j) ρ =
      Boundary.install p (x.val p ρ) (j.val p ρ) := by
  rfl

def panel (k : Boundary.Choice) (a : Source m i K Γ (I → ℤ)) (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mem) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .price (.old x)))) <|  -- b
  .bind (.read (.collect (.field .marks (.back2 x)))) <|  -- c
  .bind (.read (.collect (.field .snap (.back3 x)))) <|  -- f
  .bind (weights (.back4 a) (.old .last)) <|  -- w
  .bind (.invoke (.search k (.back4 .last) (.back3 .last) .last (.old .last))) <|  -- q
  install (.back6 x) .last

theorem panel_eq (p : Bank m i K) (ρ : Γ)
    (k : Boundary.Choice) (a : Source m i K Γ (I → ℤ)) (x : Source m i K Γ (Mem)) :
    Plan.eval p (panel k a x) ρ =
      Boundary.panel p k (a.val p ρ) (x.val p ρ) := by
  rfl

def probe (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Bool) :=
  .bind (.read (.collect (.field .active x))) <|  -- l
  .bind (.read (.collect (.field .snap (.old x)))) <|  -- f
  .bind (.read (.collect (.field .tree .last))) <|  -- u
  .invoke (.probe (.back2 .last) .last)

theorem probe_eq (p : Bank m i K) (ρ : Γ)
    (x : Source m i K Γ (Mem)) :
    Plan.eval p (probe x) ρ =
      Boundary.probe p (x.val p ρ) := by
  rfl

def marked (a : Source m i K Γ (I → ℤ)) (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mem) :=
  .bind (panel .depthZero a x) <|  -- y
  .invoke (.price (.old a) (.old x) .last)

theorem marked_eq (p : Bank m i K) (ρ : Γ)
    (a : Source m i K Γ (I → ℤ)) (x : Source m i K Γ (Mem)) :
    Plan.eval p (marked a x) ρ =
      Boundary.marked p (a.val p ρ) (x.val p ρ) := by
  rfl

def consume (a : Source m i K Γ (I → ℤ)) (b : Source m i K Γ (Bool)) (x : Source m i K Γ (Mem)) :
    Plan m i K Γ (Mem) :=
  .choose b
    (
      .bind (probe x) <|  -- yes
      .choose .last
        (
          marked (.old a) (.old x))
        (
          .read (.collect (.old x))))
    (
      .bind (probe x) <|  -- yes
      .choose .last
        (
          panel .single (.old a) (.old x))
        (
          .read (.collect (.old x))))

theorem consume_eq (p : Bank m i K) (ρ : Γ)
    (a : Source m i K Γ (I → ℤ)) (b : Source m i K Γ (Bool)) (x : Source m i K Γ (Mem)) :
    Plan.eval p (consume a b x) ρ =
      Boundary.consume p (a.val p ρ) (b.val p ρ) (x.val p ρ) := by
  rfl

end
end FastLDMI.Locals
