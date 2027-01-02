import NR15.Flake.Step
import NR15.Flake.Leaf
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

structure Handles (x x' : Chain.Task F) : Prop where
  dims : x.1 = x'.1
  snap : Snapshot x.2.1 x'.2.1
  rest : x.2.2 = x'.2.2

structure Replied (y y' : Answer F) : Prop where
  view : Posted y.1.1 y'.1.1
  ticks : y.1.2 = y'.1.2
  count : y.2 = y'.2

theorem Handles.axes (e : Handles x x') : Chain.axes x = Chain.axes x' :=
  congrArg Prod.fst e.snap.dims

theorem Handles.dark (e : Handles x x') : Chain.dark x = Chain.dark x' :=
  congrArg Prod.snd e.snap.dims

theorem Handles.size (e : Handles x x') : Chain.size x = Chain.size x' := by
  unfold Chain.size;rw [e.dims]

theorem Handles.report (e : Handles x x') (h : Replied y y') :
    Related (report x y) (report x' y') := by
  refine ⟨?_,e.axes,e.snap,h.view.toSnapshot,h.ticks⟩
  simp only [Chain.report,request,e.dims,h.count]

theorem Handles.test (e : Handles x x') : Chain.test x = Chain.test x' := by
  rw [Chain.test,Chain.test,e.size]

theorem Handles.bottom (e : Handles x x') : Handles (bottom x) (bottom x') := by
  refine ⟨?_,e.snap,e.rest⟩
  simp only [Chain.bottom,start,Chain.split,Chain.size,e.dims]

theorem Handles.leaf (e : Handles x x') (q : Chain.Leaf x y T) :
    ∃ y', Leaf x' y' T ∧ Replied y y' := by
  have d : unit x = Frost.put (unit x') x.2.1 := by simp only [unit,Frost.put,start,e.dims,e.rest]
  have q₀ := q.1
  rw [d] at q₀
  obtain ⟨a,g,p,k⟩ := Frost.transfer (unit x') e.snap q₀
  refine ⟨(a,y.2),⟨g,?_⟩,p,k,rfl⟩
  simp only [start,← e.dims]; exact q.2


end NR15.Flake
