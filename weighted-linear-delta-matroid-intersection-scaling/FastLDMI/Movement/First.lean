import FastLDMI.Movement.Cap
import FastLDMI.Window.Ruler.Share

/-! # Stopping as soon as a membership bit is set -/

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

def inside : Code (Finset W × W) Bool :=
  .bit (.var (.left .here)) (.var (.right .here))

def lookup : Code ((W → ℕ) × W) ℕ :=
  .save (.read (.var (.left .here)) (.var (.right .here)))

def first (F : Finset W) (a : W → ℕ) : List W → Evaluation ℕ
  | [] => ⟨0,[.tag,.branch,.literal,.store]⟩
  | i::l =>
    let c := run inside (F,i)
    let y := if c.value then run lookup (a,i)
      else
        let z := first F a l
        ⟨z.value,[.jump] ++ z.events ++ [.jump,.store]⟩
    ⟨y.value,[.tag,.branch,.load,.load] ++ c.events ++ [.branch] ++ y.events⟩

theorem first_fits (F : Finset W) (a : W → ℕ) (l : List W) :
    Fits (first F a l) (Ruler.first F a l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨v,t⟩ := ih
    have hv : (run inside (F,i)).value = decide (i ∈ F) := rfl
    have ht : (run inside (F,i)).events.length = 3 := rfl
    rw [first,Ruler.first]
    dsimp only
    rw [hv]
    by_cases h : i ∈ F
    · rw [if_pos (decide_eq_true h),if_pos h]
      exact ⟨rfl,le_rfl⟩
    · rw [if_neg (by simp [h]),if_neg h]
      refine ⟨v,?_⟩
      dsimp only
      rw [show Arms.Dag.steps _ = 12 from rfl]
      simp only [List.length_append,List.length_cons,List.length_nil,ht]
      omega

end
end FastLDMI.Movement
