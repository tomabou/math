import NR15.Flag.TagTree

/-! The machine maintains the previous stack up to the exposed
height. Each call on a leaf contributes exactly one value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}
variable {x y z : Frames} {v : Mark} {t u : Array} {g : Book} {w : Ids}


theorem back : Same x (pop (push x v)) := by
  refine ⟨rfl,fun i h => ?_⟩
  exact (store_other _ v h.ne).symm

theorem Same.prior (a : Same x y) : Same (pop x) (pop y) :=
  ⟨congrArg (fun i => i-1) a.1,fun i h => a.2 i (h.trans_le (Nat.sub_le _ _))⟩

theorem Same.pop (a : Same (TagTree.push x v) y) : Same x (TagTree.pop y) :=
  back.trans a.prior

theorem Same.peek (a : Same (TagTree.push x v) y) : 0 < y.1 ∧ last y = v := by
  have t : x.1+1 = y.1 := a.1
  refine ⟨by omega,?_⟩
  rw [last,← t,Nat.add_sub_cancel,← a.2 x.1 (Nat.lt_succ_self _)]
  exact store_same _ _ _

def Returns (t : Array) (a : ℕ) (S : Finset ℕ) (k : ℕ) :=
  ∀ x : Frames, ∀ {Q : Finset ℕ} {g : Book}, g.Good Q →
  ∃ b < k, ∃ y : State, loop t (push x (a,0),g) b = y ∧
    Same x y.1 ∧ y.2.Good (Q ∪ S)

theorem visit (e : t a = leaf i) : Returns t a {i} 2 := by
  intro x Q g h
  refine ⟨1,by decide,(pop (push x (a,0)),put g i),?_,back,?_⟩
  · simp [loop,scan,step,last,push,e,leaf]
  simpa using (printed (i:=i) h)

theorem again (x : State) (t : Array) (i j : ℕ) :
    loop t x (i+j) = loop t (loop t x i) j := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg (step t) h

theorem more (x : State) (t : Array) (i : ℕ) :
    loop t x (i+1) = step t (loop t x i) := rfl

end NR15.Flag.TagTree
