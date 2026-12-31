import Rank2.Forest.Collapse

/-! Internal calls which prescribe a shift are paid for by disjoint
sets of vertices, even if their containing trees subsequently merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Charge

variable {m : ℕ} {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
    {F : Atlas m I} {G : Atlas m J} {f : I → J}
    {D E : Support m}

theorem packed_count (S : H → Support m)
    (ha : ∀ i j, i ≠ j → Apart (S i) (S j))
    (hb : ∀ i, Inside (S i) E) : (∑ i, count (S i)) ≤ count E := by
  classical
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : ∃ i, S i j = true
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi,hb i j hi]
    · intro k _ hk
      simp [ha _ _ hk.symm j hi]
    · simp
  · simp only [not_exists] at h
    simp [h]

theorem extra_count (S : H → Support m)
    (ha : ∀ i j, i ≠ j → Apart (S i) (S j))
    (hb : ∀ i, Inside (S i) E) (hd : Inside D E)
    (he : ∀ i, Apart D (S i)) :
    count D + (∑ i, count (S i)) ≤ count E := by
  let T : Option H → Support m := fun o => o.elim D S
  have ht : ∀ i j, i ≠ j → Apart (T i) (T j) := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact he j
    · exact (he i).symm
    · exact ha i j (fun e => h (congrArg _ e))
  have hs : ∀ i, Inside (T i) E := by
    rintro (_|i)
    · exact hd
    · exact hb i
  have := packed_count _ ht hs
  rw [Fintype.sum_option] at this
  exact this

/-- Every frozen vertex lies in an unselected tree. -/
def Clear (F : Atlas m I) (D : Support m) :=
  ∀ i, F.selected i = true → Apart D (F.set i)

/-- The charge of successful internal calls only. -/
def mass (F : Atlas m I) (internal : I → Bool) :=
  ∑ i : {k // internal k = true}, count (F.set i)

theorem mass_bound (h : Covers F) (internal : I → Bool)
    (hc : Clear F D) (hd : Inside D E)
    (hi : ∀ i, internal i = true → F.selected i = true)
    (hb : ∀ i, internal i = true → Inside (F.set i) E) :
    count D + mass F internal ≤ count E :=
  extra_count (fun i : {k // internal k = true} => F.set i)
    (fun i j he => h.apart i j (fun e => he (Subtype.ext e)))
    (fun i => hb i i.property) hd (fun i => hc i (hi i i.property))

/-- Use the exact union so that the disjointness invariant is inherited
directly from the unselected flags of the parent trees. -/
def freeze (F : Atlas m I) (D : Support m) (internal : I → Bool) : Support m :=
  fun v => D v || decide (∃ i, internal i = true ∧ F.set i v = true)

theorem freeze_prev (F : Atlas m I) (D : Support m) (internal : I → Bool) :
    Inside D (freeze F D internal) := fun v hv => by simp [freeze,hv]

theorem freeze_add (F : Atlas m I) (D : Support m) (internal : I → Bool)
    (i : I) (hi : internal i = true) : Inside (F.set i) (freeze F D internal) := by
  intro v hv
  simp only [freeze,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨i,hi,hv⟩

theorem freeze_mass (h : Covers F) (internal : I → Bool) (hc : Clear F D)
    (hi : ∀ i, internal i = true → F.selected i = true) :
    count D + mass F internal ≤ count (freeze F D internal) :=
  mass_bound h internal hc (freeze_prev F D internal) hi (freeze_add F D internal)

omit [Fintype J] in
theorem Carries.clear (h : Carries F G f) (internal : I → Bool)
    (hd : Inside D F.active)
    (hold : ∀ i v, D v = true → F.set i v = true → G.selected (f i) = false)
    (hnew : ∀ i, internal i = true → G.selected (f i) = false) :
    Clear G (freeze F D internal) := by
  intro j hj v hv
  simp only [freeze,Bool.or_eq_true,decide_eq_true_eq] at hv
  have he : ∃ i, F.set i v = true ∧ G.selected (f i) = false := by
    rcases hv with hD|⟨i,hi,hi'⟩
    · obtain ⟨i,hi⟩ := h.old.cover _ (hd v hD)
      exact ⟨i,hi,hold i v hD hi⟩
    · exact ⟨i,hi',hnew i hi⟩
  obtain ⟨i,hi,hf⟩ := he
  cases ht : G.set j v
  · rfl
  · rw [h.new.unique (h.move i v hi) ht,hj] at hf
    contradiction

omit [Fintype J] in
theorem Carries.frozen_inside (h : Carries F G f) (internal : I → Bool)
    (hd : Inside D F.active) : Inside (freeze F D internal) G.active := by
  intro v hv
  simp only [freeze,Bool.or_eq_true,decide_eq_true_eq] at hv
  apply h.monotone
  rcases hv with hv|⟨i,_,hi⟩
  · exact hd _ hv
  · exact h.old.inside i v hi

end Rank2.Forest.Charge

