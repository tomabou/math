import NR15.Wake.Entry
import NR15.Wake.Tagged
import NR15.Flake.Whole
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR15.Handoff
open NR53.Front (Cabinet)
open NR15.Chain (Answer test start unit size Send Join bottom fixed_unit fixed_test
  fixed_bottom blank pay_send pay_join Query Desk startAt Strip args after mask report dark axes
  fixed_report fixed_dark fixed_axes)
variable {F : Type} [Field F] [DecidableEq F] {δ c₀ c₁ c₂ T : ℝ}
  {x x' : Chain.Task F} {y y' y₁ y₂ : Answer F} {z z' w w' : Cabinet F}

open NR15.Frost (Snapshot Posted)

variable {a a' b b' : Desk F} {k : ℕ} {u : Chain.Strip}

variable {j₀ j₁ : Mem ℕ} {n : ℕ}
theorem Same.entry (e : Same a a') (q : Chain.Tagged δ (u,a) (b,j₀) T) :
    ∃ b', Entry δ (u,a') (b',j₀) T ∧ Same b b' := by
  obtain ⟨y,v₀,v₁,v₂,w,d⟩ := q
  have v := e.task u
  obtain ⟨y',p,h⟩ := satisfy w.runs v
  refine ⟨_,⟨y',v₀,v₁,v₂,⟨p,(e.pairs h u).done w.both,?_,rfl,w.pay⟩,d.trans h.ticks⟩,?_⟩
  · have k := w.trial
    dsimp only at k ⊢
    rw [v.axes,e.rest] at k
    exact (v.report h).paid k
  rw [show b = after (u,a) y from w.out];exact e.ended h u




end NR15.Flake
