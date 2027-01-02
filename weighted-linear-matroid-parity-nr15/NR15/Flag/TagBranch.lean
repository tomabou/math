import NR15.Flag.TagVisit

/-! A list of calls is executed one link at a time. The child
returns to exactly the suspended continuation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}
variable {x y z : Frames} {v : Mark} {t u : Array} {g : Book} {w : Ids}

variable {D : ℕ → Finset ℕ} {K : ℕ → ℕ}
    (e : t a = branch w) (yes : ∀ i < w.1, Returns t (w.2 i) (D i) (K i))

include e
theorem down (r : Same (push x (a,i)) y) (h : i < w.1) :
    step t (y,g) = (push (push (pop y) (a,i+1)) (w.2 i,0),g) := by
  obtain ⟨u,p⟩ := r.peek
  simp only [step,ite_eq_right u.ne',p,e,branch,Bool.false_eq_true,↓reduceIte,h,child]

theorem finish (r : Same (push x (a,w.1)) y) : step t (y,g) = (pop y,g) := by
  obtain ⟨u,p⟩ := r.peek
  simp [step,u.ne',p,e,branch]

include yes
theorem children (h : g.Good Q) (x : Frames) (u : i ≤ w.1) :
    ∃ b ≤ ∑ j ∈ range i, K j, ∃ y : State,
      loop t (push x (a,0),g) b = y ∧ Same (push x (a,i)) y.1 ∧
      y.2.Good (Q ∪ (range i).biUnion D) := by
  induction i with
  | zero => exact ⟨0,Nat.zero_le _,_,rfl,⟨rfl,fun _ _ => rfl⟩,by simpa [loop,scan] using h⟩
  | succ i ih =>
    obtain ⟨b,l,⟨y,z⟩,v,r,s⟩ := ih (Nat.le_of_succ_le u)
    obtain ⟨k,m,B,d,p,t⟩ := yes i u (push (pop y) (a,i+1)) s
    refine ⟨b+1+k,?_,B,?_,(r.pop.push (a,i+1)).trans p,?_⟩
    · rw [sum_range_succ]; omega
    · rw [again,more,v,down e r u]
      exact d
    rw [range_add_one,biUnion_insert,← union_assoc]
    simpa only [union_assoc,union_comm,union_left_comm] using t

theorem joined : Returns t a ((range w.1).biUnion D) (2 + ∑ j ∈ range w.1, K j) := by
  intro x Q g h
  obtain ⟨k,m,⟨y,z⟩,v,r,s⟩ := children e yes h x le_rfl
  exact ⟨k+1,by omega,(pop y,z),by rw [more,v,finish e r],r.pop,s⟩

end NR15.Flag.TagTree
