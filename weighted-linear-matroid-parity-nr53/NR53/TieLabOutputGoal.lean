import NR53.TieLabOutputMask

/-! Bound the number of output cells by the same scaling budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

theorem output_size (a : 0 < ε) (d : ℕ) (x : Input F) :
    (outputCells x:ℝ) ≤ totalTime (Phase.total ε d) x := by
  unfold outputCells totalTime onActive
  by_cases h : 0 < x.rows ∧ 0 < x.pairs
  · rw [dite_eq_left h,ite_eq_left h.1]
    exact (Nat.cast_le.mpr (show x.pairs ≤ Phase.width ⟨x,h⟩ by
      change x.pairs ≤ 2*x.pairs
      omega)).trans ((Phase.covers_width ⟨x,h⟩ d a).trans (Phase.part _ a d))
  rw [dite_eq_right h,show (if 0 < x.rows then x.pairs else 0) = 0 by split <;> omega]
  simp

/-! State the charged materialization as part of the uniform algorithm theorem. -/
/-- The program is a single search followed by a fixed array-writing loop.
The equality of costs specifies the search time, the setup, and one read,
one write and two loop-control operations at each materialized entry. -/
def ExplicitGoal (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (p : Flow F (Input F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (x : Input F) (W : ℕ), x.bounded W →
      ∃! result : Mem Bool × ℕ,
        (materialize p).Returns x result.1 result.2 ∧
        x.correct result.1 ∧ Within ε C d x.rows x.pairs W result.2 ∧
        result.1 = tab false (outputCells x) (p.run 0 x).val ∧
        result.2 = (p.run 0 x).ticks + (8 + outputCells x*((p.run 0 x).extra+4))

theorem ExplicitGoal.goal (g : ExplicitGoal F ε) : Goal F ε := by
  obtain ⟨p,C,d,h,s⟩ := g
  refine ⟨materialize p,C,d,h,fun x W w => ?_⟩
  obtain ⟨r,⟨v,b,t,_⟩,_⟩ := s x W w
  exact ⟨r,⟨v,b,t⟩,fun _ f => Prod.ext (unique f.1 v).1 (unique f.1 v).2⟩

end NR53.Flow
