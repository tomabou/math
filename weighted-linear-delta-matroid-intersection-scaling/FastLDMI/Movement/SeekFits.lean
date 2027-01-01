import FastLDMI.Movement.Seek

/-! # One bound for the four possible exits of the doubling loop -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]
open Distance Numeric
variable [DecidableEq V]
variable [Fintype V]

theorem seek_fits (ask : ℕ → Log V T W K ℕ) (orig : ℕ → MM.Result ℕ)
    (ok : ∀ z, (ask z).within (orig z)) (k n f j : ℕ) :
    (seek ask k n f j).within (Ruler.seek orig k n f j) := by
  induction f generalizing j with
  | zero => exact seek_zero ask orig ok k n j
  | succ f ih =>
    obtain ⟨g,tg⟩ := done_fits k n j
    rw [seek,Ruler.seek]
    dsimp only
    rw [g]
    by_cases h : k ≤ j ∨ n+1 ≤ j
    · obtain ⟨z,t⟩ := ok k
      rw [if_pos (decide_eq_true h),if_pos h]
      refine ⟨z,?_⟩
      dsimp only [Log.bill] at t ⊢
      rw [show Arms.Dag.steps _ = 20 from rfl]
      simp only [units_append,units_basic,List.length_cons,List.length_nil,List.length_append]
      omega
    rw [if_neg (mt of_decide_eq_true h),if_neg h]
    obtain ⟨a,ta⟩ := ok j
    obtain ⟨s,ts⟩ := small_exact (ask j).value j
    rw [s,a]
    rw [a] at ts
    by_cases e : (orig j).value < j
    · rw [if_pos (decide_eq_true e),if_pos e]
      refine ⟨rfl,?_⟩
      dsimp only [Log.bill] at ta ⊢
      rw [show Arms.Dag.steps _ = 30 from rfl]
      simp only [units_append,units_basic,List.length_cons,List.length_nil,List.length_append,ts]
      omega
    rw [if_neg (mt of_decide_eq_true e),if_neg e]
    obtain ⟨d,td⟩ := twiceNat_exact j
    obtain ⟨b,tb⟩ := ih (j+j)
    rw [d]
    refine ⟨b,?_⟩
    dsimp only [Log.bill] at ta tb ⊢
    rw [show Arms.Dag.steps _ = 40 from rfl]
    simp only [units_append,units_basic,List.length_cons,List.length_nil,List.length_append,ts,td]
    omega

end
end FastLDMI.Movement
