import FastLDMI.Execution.Counting

/-! # Exactly one initial execution and one refinement per halving -/

namespace FastLDMI.Operational.Transcript
open Scaling.DigitSteps

variable {X S : Type} {m : ℕ} {p : Scaling.Routines X S m}

theorem counts (l : Whole.Tape p) :
    (l.filterMap initial).length = (Whole.highlights l).count .first ∧
    (l.filterMap later).length = (Whole.highlights l).count .next := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t h =>
    unfold Whole.highlights at *
    cases a with
    | reduction e => exact h
    | scaling b =>
      cases b with
      | unit o =>
        cases o <;> simp [Whole.pick,event,mark,initial,later,h.1,h.2]
      | first | next =>
        simp [Whole.pick,event,initial,later,h.1,h.2]

theorem rounds_count (k : ℕ) :
    (rounds k).count .first = 0 ∧ (rounds k).count .next = k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k h => simp [rounds,h.1,h.2]

end FastLDMI.Operational.Transcript

