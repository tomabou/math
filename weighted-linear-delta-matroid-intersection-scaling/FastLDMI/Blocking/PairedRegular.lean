import FastLDMI.Blocking.Paired

/-! Reindexing regular supports of the duplicated table. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Paired
open LDMI Finset MM
noncomputable section

variable {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    {A : LDMI.Mat U K} {m : U → U} {term t s B : Finset U}
    {axis : Axis U} {x y : Axes U U} {i : U}



theorem proj_inj (h : Involution term m) (ht : t ⊆ term)
    (hs : ∀ i ∈ s, i ∉ term) (hr : ∀ i ∈ s, m i ∉ s) :
    Set.InjOn (proj m) (axes t s : Set (Axes U U)) := by
  intro a ha b hb hab
  rcases a with i | (i | i) <;> rcases b with j | (j | j) <;>
    simp [axes, proj] at ha hb hab ⊢
  · exact hab
  · exact hs _ hb (hab ▸ ht ha)
  · exact h.other _ (hs _ hb) (hab ▸ ht ha)
  · exact hs _ ha (hab.symm ▸ ht hb)
  · exact hab
  · exact hr _ hb (hab ▸ ha)
  · exact h.other _ (hs _ ha) (hab.symm ▸ ht hb)
  · exact hr _ ha (hab.symm ▸ hb)
  · rw [← h.invol i (hs _ ha), hab, h.invol j (hs _ hb)]

theorem orientation (h : Involution term m) (hb : Closed term m B) :
    ∃ s : Finset U, (∀ i ∈ s, i ∉ term) ∧ (∀ i ∈ s, m i ∉ s) ∧
      support m (B ∩ term) s = B := by
  let e := Fintype.equivFin U
  let s := B.filter fun i => i ∉ term ∧ e i < e (m i)
  have hs : ∀ i ∈ s, i ∉ term := fun _ hi => (mem_filter.mp hi).2.1
  refine ⟨s,hs,?_,?_⟩
  · intro i hi hmi
    have ha := (mem_filter.mp hi).2.2
    have hc := (mem_filter.mp hmi).2.2
    rw [h.invol i (hs i hi)] at hc
    exact not_lt_of_ge ha.le hc
  · ext i
    rw [support_iff h inter_subset_right hs]
    constructor
    · rintro (hi|hi|⟨hi,hmi⟩)
      · exact (mem_inter.mp hi).1
      · exact (mem_filter.mp hi).1
      · have hmm := hb _ (mem_filter.mp hmi).1 (hs _ hmi)
        rwa [h.invol i hi] at hmm
    · intro hi
      by_cases ht : i ∈ term
      · exact .inl (mem_inter.mpr ⟨hi,ht⟩)
      have hn : e i ≠ e (m i) := fun he => h.disjoint i ht (e.injective he.symm)
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · exact .inr (.inl (mem_filter.mpr ⟨hi,ht,hlt⟩))
      · refine .inr (.inr ⟨ht, mem_filter.mpr ⟨hb _ hi ht,h.other i ht,?_⟩⟩)
        rwa [h.invol i ht]

theorem expand_on (ht : t ⊆ term) (hs : ∀ i ∈ s, i ∉ term)
    (hx : x ∈ axes t s) (hy : y ∈ axes t s) :
    expand A term m x y = A (proj m x) (proj m y) := by
  simp [expand, valid_of_mem ht hs hx, valid_of_mem ht hs hy]

theorem expand_reg_iff (h : Involution term m) (ht : t ⊆ term)
    (hs : ∀ i ∈ s, i ∉ term) (hr : ∀ i ∈ s, m i ∉ s) :
    Reg (expand A term m) (axes t s) ↔ Reg A (support m t s) := by
  rw [← support_eq]
  have p : Relabel (axes t s) ((axes t s).image (proj m)) (proj m) :=
    ⟨fun _ hi => mem_image_of_mem _ hi, fun _ _ ha hb => proj_inj h ht hs hr ha hb,
      fun _ hi => mem_image.mp hi⟩
  exact p.reg (fun _ hx _ hy => expand_on ht hs hx hy)

theorem no_dupes (_h : Involution term m) (hA : Reg (expand A term m) (axes t s)) :
    ∀ i ∈ s, m i ∉ s := by
  obtain ⟨ht,hs⟩ := alloc_of_reg hA
  intro i hi hmi
  let a : Axes U U := .inr (.inr i)
  let b : Axes U U := .inr (.inl (m i))
  have ha : a ∈ axes t s := by simpa [a,axes]
  have hb : b ∈ axes t s := by simpa [b,axes]
  let c : Axes U U → K := fun j => LDMI.basis a j - (1:K) * LDMI.basis b j
  have hn : Null (expand A term m) (axes t s) c := by
    constructor
    · intro j hj
      have xa : j ≠ a := fun e => hj (e.symm ▸ ha)
      have xb : j ≠ b := fun e => hj (e.symm ▸ hb)
      simp [c,LDMI.basis,xa,xb]
    · intro j hj
      unfold c
      rw [mv_sub,mv_basis,mv_basis,one_mul,sub_eq_zero,expand_on ht hs hj ha,
        expand_on ht hs hj hb]
      rfl
  have hne : a ≠ b := by simp [a,b]
  simpa [c,LDMI.basis,hne] using hA _ hn a

theorem project (h : Involution term m) (hA : Reg (expand A term m) (axes t s)) :
    Reg A (support m t s) ∧ Closed term m (support m t s) ∧
    support m t s ∩ term = t := by
  obtain ⟨ht,hs⟩ := alloc_of_reg hA
  exact ⟨(expand_reg_iff h ht hs (no_dupes h hA)).mp hA, support_closed h ht hs,
    support_inter h ht hs⟩

theorem lift (h : Involution term m) (hA : Reg A B) (hb : Closed term m B) :
    ∃ s, Reg (expand A term m) (axes (B ∩ term) s) := by
  obtain ⟨s,hs,hr,heq⟩ := orientation h hb
  exact ⟨s, (expand_reg_iff h inter_subset_right hs hr).mpr (by rwa [heq])⟩

end
end FastLDMI.Blocking.Paired
