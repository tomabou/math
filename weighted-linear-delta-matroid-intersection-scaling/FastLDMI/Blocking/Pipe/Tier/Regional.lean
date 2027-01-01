import FastLDMI.Blocking.Pipe.Tree.Main
import FastLDMI.Global.Finder.Compressed

/-! Pivots restricted to still available coordinates. Conjugate rows of consumed coordinates will not be read again. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

theorem same_pivot (a : Alt A) (b : Alt B) (p : Pivot A Q B)
    (q : Pivot C Q D) (w : Arms.Agree A C W) (s : Q ⊆ W) :
    Arms.Agree B D (W \ Q) := by
  intro i h j k
  let y : V → K := LDMI.basis j
  let x := swapOn Q y (mv B y)
  have r : Supp W x := by
    intro u m
    have n : u ∉ Q := fun z => m (s z)
    have e : u ≠ j := fun z => m (z ▸ (mem_sdiff.mp k).1)
    simp [x,y,swapOn,n,LDMI.basis,e]
  have eq : ∀ i ∈ W, mv A x i = mv C x i := fun i m => mv_congr r (w i m)
  have t : mv A x = swapOn Q (mv B y) y := p.symm a b y
  have f : swapOn Q x (mv C x) = y := by
    ext i
    by_cases m : i ∈ Q
    · rw [swapOn,if_pos m,← eq i (s m),t,swapOn,if_pos m]
    simp [x,swapOn,m]
  have e := congrFun (q x) i
  rw [f,swapOn,if_neg (mem_sdiff.mp h).2,←eq i (mem_sdiff.mp h).1,t,
    swapOn,if_neg (mem_sdiff.mp h).2] at e
  simpa [y] using e.symm

structure Partial (A : Matrix V V K) (W Q : Finset V) (B : Matrix V V K) : Prop where
  before : Alt A
  after : Alt B
  sub : Q ⊆ W
  valid : ∃ C : Matrix V V K, Alt C ∧ Pivot A Q C ∧ Arms.Agree C B (W \ Q)

end
end FastLDMI.Blocking.Tree.Tier
