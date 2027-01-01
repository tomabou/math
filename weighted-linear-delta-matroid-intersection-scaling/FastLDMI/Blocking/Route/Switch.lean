import FastLDMI.Blocking.Route.Except

/-! Move one chosen position to a later copy of the same row. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}


def swapIn (P : Finset I) (i j : I) := insert j (P.erase i)

def move (w : I → K) (i j : I) := w + w j • difference K i j

omit [Fintype I] in
theorem move_sup (h : Supp (swapIn P i j) w) (m : i ∈ P) :
    Supp P (move w i j) := by
  intro k n
  have z : k ≠ i := fun e => n (e.symm ▸ m)
  by_cases y : k=j
  · subst k
    simp [move,difference,LDMI.basis,z]
  have e : k ∉ swapIn P i j := by simp [swapIn,n,y]
  simp [move,difference,LDMI.basis,z,y,h _ e]

theorem move_dot (r : z i = z j) : move w i j ⬝ᵥ z = w ⬝ᵥ z := by
  simp [move,add_dotProduct,smul_dotProduct,diff_dot,r]

omit [Fintype I] in
theorem move_zero (h : Supp (swapIn P i j) w) (k : i ≠ j)
    (e : move w i j = 0) : w = 0 := by
  have v : i ∉ swapIn P i j := by simp [swapIn,k]
  have r := congrFun e i
  simp [move,difference,LDMI.basis,h _ v,k] at r
  simpa [move,r] using e

theorem Except.swap (e : Except A S P x y i u)
    (h : Works A S P x y) (m : i ∈ P \ S)
    (r : Same A x y i j) (n : j ∉ S)
    (k : i ≠ j) (z : u ⬝ᵥ A j ≠ 0) :
    Works A S (swapIn P i j) x y := by
  obtain ⟨v,w⟩ := mem_sdiff.mp m
  refine ⟨?_,?_⟩
  · have d : swapIn P i j ∩ S = P ∩ S := by
      ext k
      simp only [swapIn,mem_inter,mem_insert,mem_erase]
      grind
    rw [d,h.1]
  intro b q g l t
  have y' : Except A S P x y i (move b i j) := by
    refine ⟨move_sup q v,?_,by rw [move_dot r.1,l],by rw [move_dot r.2.1,t]⟩
    intro a p c
    rw [move_dot (r.2.2 a)]
    apply g
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨c,(mem_sdiff.mp p).1⟩),
      (mem_sdiff.mp p).2⟩
  have b0 := e.test h y' z (by
    rw [move_dot (r.2.2 j)]
    exact g _ (mem_sdiff.mpr ⟨mem_insert_self ..,n⟩))
  rw [move_zero q k b0]
  exact fun _ => rfl

omit [Field K] [Fintype I] in
theorem via_swap (_m : i ∈ Q) (n : j ∉ Q) (lt : i < j)
    (b : Beats P (swapIn Q i j)) : Beats P Q := by
  intro a h k
  have first (v : i < j) (lo : a ≤ i) : ∃ r ∈ P, r ∉ Q ∧ a < r := by
    by_cases u : j ∈ P
    · exact ⟨j,u,n,lo.trans_lt v⟩
    obtain ⟨r,q,s,l⟩ := b j (mem_insert_self ..) u
    exact ⟨r,q,fun x => s (mem_insert_of_mem (mem_erase.mpr ⟨(v.trans l).ne',x⟩)),
      (lo.trans_lt v).trans l⟩
  by_cases v : a=i
  · exact first lt v.le
  obtain ⟨r,q,s,l⟩ := b _ (mem_insert_of_mem (mem_erase.mpr ⟨v,h⟩)) k
  by_cases u : r=i
  · exact first lt (l.le.trans u.le)
  exact ⟨r,q,fun x => s (mem_insert_of_mem (mem_erase.mpr ⟨u,x⟩)),l⟩

end
end FastLDMI.Blocking.Route
