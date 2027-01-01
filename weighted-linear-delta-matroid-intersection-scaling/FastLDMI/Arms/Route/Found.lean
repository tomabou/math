import FastLDMI.Arms.Route.Axes

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

omit [Fintype I] [DecidableEq I] in
theorem pairs_pos (w : a.Nonempty) : (pairs a).Nonempty := by
  obtain ⟨i,k⟩ := w
  exact ⟨inl i,by simp [pairs,k]⟩

omit [Fintype I] [DecidableEq I] in
theorem pairs_nonempty (w : (pairs a).Nonempty) : a.Nonempty := by
  obtain ⟨i,k⟩ := w
  cases i with
  | inl i | inr i => exact ⟨i,by simpa [pairs] using k⟩

theorem works_pair (m : Neutral B) (e : Alt B) (v : l ≠ r) (w : a.Nonempty)
    (k : Reg B (axes {l,r} a)) :
    Works hub (interior B) univ (source B l) (source B r) (pairs a) :=
  ⟨⟨subset_univ _,whole_pair _,pairs_pos w⟩,(acceptance m e v w).mp k⟩

theorem Answer.selected (m : Neutral B) (e : Alt B) (v : l ≠ r)
    (y : {l,r} ⊆ live) (k : Reg B (axes {l,r} a))
    (z : Answer hub (interior B) univ (source B l) (source B r) s) :
    Query.Selected B live 1 {l,r} (decode s) 1 := by
  have w : ∀ b : Finset I, b.Nonempty → Reg B (axes {l,r} b) →
      Works hub (interior B) univ (source B l) (source B r) (pairs b) :=
    fun _ => works_pair m e v
  have h : ∀ q : Finset I, q.Nonempty → Reg B (axes {l,r} q) →
      hit hub (interior B) univ (source B l) (source B r) :=
    fun q n p => ⟨_,subset_univ _,whole_pair q,(w _ n p).2⟩
  refine ⟨y,?_,?_,by simp [v],le_rfl,fun z => (lt_irrefl _ z).elim⟩
  · rcases z with ⟨rfl,g⟩|⟨t,_⟩
    · have u : a = ∅ := not_nonempty_iff_eq_empty.mp (fun n => g (h _ n k))
      simpa [u,decode] using k
    have j := packed_pair t.1.whole
    have n := pairs_nonempty (j.symm ▸ t.1.nonempty)
    exact (acceptance m e v n).mpr (by rw [j];exact t.2)
  intro q n p
  by_cases b : q.Nonempty
  · rcases z with ⟨_,g⟩|⟨t,u⟩
    · exact (g (h _ b p)).elim
    have j := packed_pair t.1.whole
    have a : s ⊆ pairs q := j ▸ sub_pair.mpr n
    have o := u _ a (w _ b p)
    exact Subset.antisymm (sub_pair.mp ((j.trans o).symm.subset)) n
  exact Subset.antisymm (by rw [not_nonempty_iff_eq_empty.mp b];simp) n

omit [DecidableEq T] [DecidableEq I] in
theorem stopped (m : Neutral B) (z : ∀ t ⊆ live, ∀ a, Reg B (axes t a) → t = ∅) :
    Query.Selected B live 1 ∅ ∅ 0 :=
  ⟨empty_subset _,by rw [axes_empty]; exact reg_empty _,fun _ _ => m _,
    by simp,Nat.zero_le _,fun _ t n _ a _ k => z _ n a k⟩

end FastLDMI.Arms.Route
