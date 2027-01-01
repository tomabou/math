import FastLDMI.Blocking.Pipe.Tree.PullBack

/-! Padding by inactive coordinates preserves regular principal submatrices and absence of neutral exchanges. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

namespace Board
variable (o : Board T I N)

def entry (A : Mat (Axes T I) K) : Option (Axes T I) → Option (Axes T I) → K
  | some i, some j => A i j
  | _,_ => 0

def pad (A : Mat (Axes T I) K) : Sq K N :=
  Matrix.of fun i j => entry A (o.unpack i) (o.unpack j)

theorem alt (h : Alt A) : Alt (o.pad A) := by
  constructor
  · intro i
    simp only [pad,Matrix.of_apply]
    cases o.unpack i <;> simp [entry,h.diag]
  intro i j
  simp only [pad,Matrix.of_apply]
  cases o.unpack i <;> cases o.unpack j <;> simp [entry]
  exact h.skew _ _

theorem reg :
    Reg (o.pad A) (o.terms S ∪ o.pairs U) ↔ Reg A (axes S U) := by
  rw [← o.mapped]
  exact reg_image o.injective fun _ _ _ _ => by simp [pad,entry]

theorem clean (e : N%2=0) (h : Alt A) (m : ∀ d, Reg A (axes ∅ d) → d = ∅) :
    Arms.Clean anchor (o.pad A) (o.pairs univ) := by
  refine ⟨anchored e,o.alt h,o.whole _,?_⟩
  intro H u p v
  have b := o.pull_pair u p
  have w : Reg A (axes ∅ (o.restoreI H)) := o.reg.mp (by simp [terms,b,v])
  rw [← b,m _ w]
  simp [pairs]

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
