import NR15.Flake.Branch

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


open NR15.Bisect
theorem Handles.join {a a' b b' : Answer F} (e : Handles x x')
    (j : Replied a a') (k : Replied b b') (v : Join ((x,a),b) y T) :
    Join ((x',a'),b') (Chain.merge x' a' b') T ∧ Replied y (Chain.merge x' a' b') := by
  refine ⟨⟨rfl,?_,v.2.2⟩,?_⟩
  · dsimp only;rw [← e.axes];exact v.2.1
  rw [v.1]
  refine ⟨k.view,?_,?_⟩
  · simp only [Chain.merge,Chain.ans,e.axes,j.ticks,k.ticks]
  · simp only [Chain.merge,Chain.ans,j.count,k.count]

theorem induce {q : Branch.Request (Chain.Task F) (Answer F)} (v : Chain.Tree δ q)
    (e : Handles q.arg x') :
    ∃ y', Tree δ (⟨x',y',q.height,q.time⟩ : Branch.Request (Chain.Task F) (Answer F)) ∧
      Replied q.val y' := by
  induction v generalizing x' with
  | @leaf s d h a =>
    obtain ⟨y,w,b⟩ := e.leaf a
    exact ⟨y,.leaf (e.test.symm.trans d) h w,b⟩
  | @node s l u w d h eq _ _ m n g t j left right =>
    have ll : Handles l.arg (bottom x') := by rw [← eq];exact e.bottom
    obtain ⟨a,w₁,b⟩ := left ll
    obtain ⟨v,q₀⟩ := e.send b t
    obtain ⟨c,w₂,r⟩ := right q₀
    obtain ⟨p,y⟩ := e.join b r j
    exact ⟨_,.node (e.test.symm.trans d) h rfl w₁ w₂ m n g v p,y⟩

theorem satisfy (v : Chain.Result δ x y T) (e : Handles x x') :
    ∃ y', Result δ x' y' T ∧ Replied y y' := by
  obtain ⟨y',r,w⟩ := induce (q:=⟨x,y,size x,T⟩) v e
  dsimp only at r
  rw [e.size] at r
  exact ⟨_,r,w⟩


end NR15.Flake
