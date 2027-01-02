import NR15.Flake.Tree
import NR15.Flake.Spend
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


structure Same (a a' : Desk F) : Prop where
  snap : Snapshot a.1 a'.1
  rest : a.2 = a'.2

theorem Same.task (e : Same a a') (u : Chain.Strip) :
    Handles (startAt (u,a)) (startAt (u,a')) := by
  refine ⟨rfl,e.snap,?_⟩
  simp only [startAt,e.rest]

theorem Same.pairs (e : Same a a') (h : Replied y y') (u : Chain.Strip) :
    Pairs (args (u,a) y) (args (u,a') y') := by
  have v := e.task u
  refine ⟨v.report h,?_,?_⟩
  · simp only [args,v.dark];rfl
  · simp only [args,e.rest]

theorem Same.ended (e : Same a a') (h : Replied y y') (u : Chain.Strip) :
    Same (after (u,a) y) (after (u,a') y') := by
  have v := e.task u
  refine ⟨h.view.toSnapshot,Prod.ext (e.pairs h u).second.turn ?_⟩
  simp only [after,v.axes,(v.report h).use,e.rest]

theorem Same.whole (e : Same a a') (q : Chain.Whole δ (u,a) b T) :
    ∃ b', Whole δ (u,a') b' T ∧ Same b b' := by
  obtain ⟨y,v₀,v₁,v₂,w⟩ := q
  have v := e.task u
  obtain ⟨y',p,h⟩ := satisfy w.runs v
  refine ⟨_,⟨y',v₀,v₁,v₂,p,(e.pairs h u).done w.both,?_,rfl,w.pay⟩,?_⟩
  · have k := w.trial
    dsimp only at k ⊢
    rw [v.axes,e.rest] at k
    exact (v.report h).paid k
  rw [w.out];exact e.ended h u


end NR15.Flake
