import FastLDMI.Execution.Surface.Return
import FastLDMI.Execution.ScalarBound.Tape

/-! # Bounds on physical digit instructions after call expansion -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

open Scaling Scaling.DigitSteps Scaling.ScalarBound
variable {X S : Type} {m b : ℕ} {p : Routines X S m} {t : Whole.Tape p}
    {l : List Piece} {o : Op}

theorem from_digit (m : Piece.digit o ∈ l) : Sum.inr o ∈ outline l :=
  List.mem_flatMap.mpr ⟨.digit o,m,List.mem_singleton_self _⟩

theorem from_summary (h : Sum.inr o ∈ t.flatMap summary) :
    Whole.Event.scaling (.unit o) ∈ t ∨ Sum.inr o ∈ returned := by
  obtain ⟨e,d,w⟩ := List.mem_flatMap.mp h
  cases e with
  | reduction => simp [summary] at w
  | scaling a =>
    cases a with
    | unit =>
      simp only [summary,List.mem_singleton,Sum.inr.injEq] at w
      subst o
      exact .inl d
    | first | next => exact .inr w

theorem digit_permitted (h : outline l = t.flatMap summary) (a : protects b t)
    (u : Piece.digit o ∈ l) : permits m b o := by
  have w := from_digit u
  rw [h] at w
  rcases from_summary w with z | z
  · exact a _ z
  · simp only [returned,List.mem_cons,List.not_mem_nil,or_false,Sum.inr.injEq] at z
    rcases z with rfl | rfl | rfl | rfl <;> trivial

theorem half_origin (h : outline l = t.flatMap summary)
    {x : Int} (u : Piece.digit (.half x) ∈ l) :
    Whole.Event.scaling (.unit (.half x)) ∈ t := by
  have w := from_digit u
  rw [h] at w
  exact (from_summary w).resolve_right (by simp [returned])

end
end FastLDMI.CallTree

