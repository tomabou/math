import FastLDMI.Blocking.Route.Improve

/-! Every selected nonsource has a chain of selected predecessors.
In the exchange graph the chain goes from the displaced source to the
selected position. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


inductive Chain (A D : I → I → K) (S P : Finset I) (q : I) : I → Prop where
  | source : q ∈ P ∩ S → Chain A D S P q q
  | step {i j} : Chain A D S P q i → j ∈ P \ S → i < j → D j i ≠ 0 → Chain A D S P q j

omit [Fintype I] in
theorem Chain.chosen (h : Chain A D S P q i) : i ∈ P := by
  cases h with
  | source m => exact (mem_inter.mp m).1
  | step _ m _ _ => exact (mem_sdiff.mp m).1

theorem Chain.walk (h : Chain A D S P q i) (s : I) (sub : P ⊆ L) (e : i ≤ t) :
    q ∈ P ∩ S ∧ ∃ l, Walk (exchange A D S P s q) (before L t) i q l := by
  induction h with
  | source m => exact ⟨m,_,.stop (mem_before.mpr ⟨sub (mem_inter.mp m).1,e⟩)⟩
  | @step i j h m lt g ih =>
    have le := lt.le.trans e
    obtain ⟨p,l,r⟩ := ih le
    have z := Walk.add (A:=exchange A D S P s q) (a:=i) (b:=j)
      (mem_before.mpr ⟨sub h.chosen,le⟩)
      (by rwa [exchange_target h.chosen])
      (Walk.stop (mem_before.mpr ⟨sub (mem_sdiff.mp m).1,e⟩))
    exact ⟨p,_,r.join z⟩

theorem Dual.ancestry (d : Dual A S P x y D) (o : Tri A) {i : I} (p : i ∈ P) :
    ∃ q, Chain A D S P q i := by
  by_cases u : i ∈ S
  · exact ⟨i,.source (mem_inter.mpr ⟨p,u⟩)⟩
  have e := mem_sdiff.mpr ⟨p,u⟩
  obtain ⟨j,m,l,r⟩ := d.predecessor o e
  obtain ⟨q,h⟩ := d.ancestry o m
  exact ⟨q,.step h e l r⟩
termination_by (P.filter (· < i)).card
decreasing_by
  exact card_lt_card ⟨fun a v => mem_filter.mpr
    ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.trans l⟩,
    fun k => lt_irrefl j (mem_filter.mp (k (mem_filter.mpr ⟨m,l⟩))).2⟩

/-- Actual reachability after a successful rectangular pivot.
No acyclicity of the Schur complement is assumed. -/
inductive Live (A D : I → I → K) (S L P : Finset I) : I → Prop where
  | source {i} : i ∈ L → i ∈ S → i ∉ P → Live A D S L P i
  | step {i j} : Live A D S L P i → j ∈ L → j ∉ S → j ∉ P →
      D i ⬝ᵥ A j ≠ 0 → Live A D S L P j

omit [LinearOrder I] in
theorem Live.unused (h : Live A D S L P i) : i ∉ P := by cases h <;> assumption
omit [LinearOrder I] in
theorem Live.mem (h : Live A D S L P i) : i ∈ L := by cases h <;> assumption

def Later (D : I → I → K) (P : Finset I) (i : I) : Prop :=
  ∀ j ∈ P, j ≤ i → D i j = 0

theorem Later.forward (g : Later D P i) (d : Dual A S P x y D) (o : Tri A)
    (r : D i ⬝ᵥ A j ≠ 0) : i < j := by
  by_contra! l
  apply r
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with u|u
  · have hz : D i k = 0 := by
      by_cases v : k ∈ P
      · exact g k v u.le
      rw [d.off i k v,if_neg u.ne']
    rw [hz,zero_mul]
  rw [o j k (l.trans u),mul_zero]

end
end FastLDMI.Blocking.Route
