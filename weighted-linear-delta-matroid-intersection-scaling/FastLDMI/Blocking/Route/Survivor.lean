import FastLDMI.Blocking.Route.Ancestry

/-! The support of a surviving row operation is strictly later than
the row itself. The result follows from global reverse lexicographic
optimality. It does not require inspecting a comparison trace. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


def Reached (A D : I → I → K) (S L P : Finset I) (i : I) : Prop :=
  ∃ s ∈ S \ P, ∀ q, ∃ l, Walk (exchange A D S P s q) (before L i) s i l

theorem Best.later (b : Best A S L P x y) (d : Dual A S P x y D) (o : Tri A)
    (h : Reached A D S L P i) (n : i ∉ P) : Later D P i := by
  intro j m le
  by_contra r
  obtain ⟨s,f,k⟩ := h
  obtain ⟨q,z⟩ := d.ancestry o m
  obtain ⟨t,l,v⟩ := z.walk s b.1 le
  have a : Anchor S P s q := ⟨f,t⟩
  obtain ⟨u,w⟩ := k q
  have e := Walk.add w.finish (a.edge A D) v
  exact b.no_return d a n ((w.join e).join
    (.add v.finish (b:=i) (by rwa [exchange_target m]) (.stop w.start)))
    (by simp)

theorem Live.reached (h : Live A D S L P i) (b : Best A S L P x y)
    (d : Dual A S P x y D) (o : Tri A) : Reached A D S L P i := by
  induction h with
  | source m v n =>
    exact ⟨_,mem_sdiff.mpr ⟨v,n⟩,fun _ => ⟨_,.stop (mem_before.mpr ⟨m,le_rfl⟩)⟩⟩
  | @step i j h m v n r ih =>
    have e := (b.later d o ih h.unused).forward d o r
    obtain ⟨s,k,u⟩ := ih
    refine ⟨s,k,?_⟩
    intro q
    obtain ⟨l,w⟩ := u q
    have a : before L i ⊆ before L j :=
      fun p hp => mem_before.mpr ⟨(mem_before.mp hp).1,(mem_before.mp hp).2.trans e.le⟩
    exact ⟨_,.add (mem_before.mpr ⟨m,le_rfl⟩) (by rwa [exchange_via n v]) (w.mono a)⟩

theorem Live.later (h : Live A D S L P i) (b : Best A S L P x y)
    (d : Dual A S P x y D) (o : Tri A) : Later D P i :=
  b.later d o (h.reached b d o) h.unused

theorem Live.forward (h : Live A D S L P i) (b : Best A S L P x y)
    (d : Dual A S P x y D) (o : Tri A) (r : D i ⬝ᵥ A j ≠ 0) : i < j :=
  (h.later b d o).forward d o r

/-- A zero suffix on an arbitrary value column remains a zero suffix
when observing the surviving rows. -/
theorem Later.suffix (h : Later D P i) (d : Dual A S P x y D)
    (zero : ∀ j ∈ insert i P, i ≤ j → z j = 0) : D i ⬝ᵥ z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases m : j ∈ P
  · rcases le_total j i with v|v
    · rw [h j m v,zero_mul]
    rw [zero _ (mem_insert_of_mem m) v,mul_zero]
  by_cases e : i=j
  · subst j
    rw [zero _ (mem_insert_self ..) le_rfl,mul_zero]
  rw [d.off i j m,if_neg e,zero_mul]

end
end FastLDMI.Blocking.Route
