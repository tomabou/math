import NR15.Flake.Hands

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


theorem Handles.split (e : Handles x x') : Chain.split x = Chain.split x' := by
  rw [Chain.split,Chain.split,e.size]

theorem Handles.segment (e : Handles x x') : Chain.segment x = Chain.segment x' := by
  rw [Chain.segment,Chain.segment,e.axes,e.split,e.rest,e.dims]

theorem Handles.changes (e : Handles x x') (h : Replied y y') :
    Pairs (Chain.changes x y) (Chain.changes x' y') := by
  have a : Chain.added x = Chain.added x' := by
    simp only [Chain.added,mask,start,e.axes,e.split,e.dims]
  refine ⟨e.report h,?_,?_⟩
  · simp only [Chain.changes,Handoff.batch,e.dark,a]
  · simp only [Chain.changes,Handoff.batch,e.rest,h.view.view]

theorem Handles.next (e : Handles x x') (h : Replied y y') :
    Handles (Chain.next x y) (Chain.next x' y') := by
  refine ⟨?_,h.view.toSnapshot,?_⟩
  · simp only [Chain.next,start,e.split,e.dims]
  exact Prod.ext (e.changes h).cross (by
    change Handoff.use (Chain.report x y) _ _ _ = Handoff.use (Chain.report x' y') _ _ _
    rw [(e.report h).use,e.axes,e.split,e.segment])

theorem Handles.send {u : Chain.Task F} (e : Handles x x') (h : Replied y y')
    (b : Send δ (x,y) u T) : Send δ (x',y') (Chain.next x' y') T ∧
      Handles u (Chain.next x' y') := by
  have q : Journal.PaidAt δ (ask (Chain.report x y) (Chain.axes x) (Chain.split x)
      (Chain.segment x)) T := b.asks
  refine ⟨⟨rfl,(e.changes h).ready b.contacts,?_,?_,?_⟩,?_⟩
  · rw [e.axes,e.split,e.segment] at q;exact (e.report h).paid q
  · dsimp only;rw [← e.split];exact b.num
  · dsimp only;rw [← e.split,← e.axes];exact b.size
  · rw [b.out];exact e.next h


end NR15.Flake
