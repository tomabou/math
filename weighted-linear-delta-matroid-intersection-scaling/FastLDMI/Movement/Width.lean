import FastLDMI.Movement.Record

/-! # Descending comparisons to compute the batch width -/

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

/-- Multiplication on indices, followed by a scalar comparison. -/
def squareTest (j d : ℕ) : Evaluation Bool :=
  let x := j * j
  ⟨decide (x ≤ d),[.load,.load,.arithmetic,.load,.compare]⟩

def width (d : ℕ) : ℕ → Evaluation ℕ
  | 0 => ⟨0,[.tag,.branch,.literal,.store]⟩
  | j+1 =>
    let g := squareTest (j+1) d
    let p : Evaluation ℕ :=
      if g.value then ⟨j+1,[.load,.store]⟩
      else
        let r := width d j
        ⟨r.value,[.index,.jump] ++ r.events ++ [.jump]⟩
    ⟨p.value,[.tag,.branch,.load] ++ g.events ++ [.branch] ++ p.events⟩

theorem width_fits (d j : ℕ) : Fits (width d j) (Flight.lookup d j) := by
  induction j with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ j ih =>
    rw [width,Flight.lookup]
    dsimp only [squareTest]
    by_cases h : (j+1)*(j+1) ≤ d
    · rw [if_pos (decide_eq_true h),if_pos h]
      exact ⟨rfl,show 11 ≤ 14 by decide⟩
    rw [if_neg (by simp [h]),if_neg h]
    refine ⟨ih.1,?_⟩
    dsimp only
    rw [show Arms.Dag.steps _ = 12 from rfl]
    simp only [List.length_append,List.length_cons,List.length_nil]
    have := ih.2
    omega

theorem width_value (d j : ℕ) : (width d j).value = min j d.sqrt :=
  (width_fits d j).1.trans (Flight.lookup_ok d j).1

end
end FastLDMI.Movement
