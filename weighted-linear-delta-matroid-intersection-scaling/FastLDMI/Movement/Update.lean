import FastLDMI.Movement.Scale
import FastLDMI.Window.Ruler.Minimum

/-! # The branch in the minimum scan -/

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

abbrev Cell (W : Type) := Finset W × (W → Option ℕ) × W × Option ℕ

def update : Code (Cell W) (Option ℕ) :=
  let i : Slot (Cell W) W := .right (.right (.left .here))
  let prev : Slot (Cell W) (Option ℕ) := .right (.right (.right .here))
  .save (.test (.bit (.var (.left .here)) (.var i))
    (.cases (.read (.var (.right (.left .here))) (.var i))
      (.var prev)
      (.cases (.var (.right prev))
        (.some (.var (.left .here)))
        (.some (.test (.le (.var (.right (.left .here))) (.var (.left .here)))
          (.var (.right (.left .here))) (.var (.left .here))))))
    (.var prev))

def next (F : Finset W) (q : W → Option ℕ) (i : W) (r : Option ℕ) :=
  if i ∈ F then
    match q i with
    | some n => Numeric.Tree.pushBound n r
    | none => r
  else r

theorem update_fits (F : Finset W) (q : W → Option ℕ) (i : W) (r : Option ℕ) :
    (run update (F,q,i,r)).value = next F q i r ∧
    (run update (F,q,i,r)).events.length ≤ 22 := by
  by_cases h : i ∈ F
  · cases e : q i <;> cases r <;>
      simp [update,run,Slot.get,Evaluation.cond,Evaluation.option,next,
        Numeric.Tree.pushBound,h,e]
    split <;> simp_all
  · simp [update,run,Slot.get,Evaluation.cond,Evaluation.option,next,h]

end
end FastLDMI.Movement
