import Rank2.Internal.Mask

/-! Dense packing of an arbitrary mask. The first occupied position
is the least selected vertex in the supplied order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m k : ℕ} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {x y : Fin m} {S : Set (Fin m)} {σ f : Fin m → Fin m}

theorem slots_le (S : Set (Fin m)) : S.ncard ≤ m := by
  simpa using Set.ncard_le_ncard (Set.subset_univ S)

theorem slots_lt (hx : x ∉ S) : S.ncard < m := by
  have hh := slots_le (insert x S)
  rw [Set.ncard_insert_of_notMem hx] at hh
  exact hh

theorem rank_lt (ho : Ordered p σ) (x : Fin m) : p.rank x < m := by
  obtain ⟨i,rfl⟩ := ho.surj x
  rw [ho i]
  exact i.isLt

def before (p : Priority G) (S : Set (Fin m)) (k : ℕ) :=
  {x ∈ S | p.rank x < k}

theorem before_step (ho : Ordered p σ) (i : Fin m) (S : Set (Fin m)) :
    before p S (i.val+1) = if included S (σ i) then insert (σ i) (before p S i.val)
      else before p S i.val := by
  have he (x) : p.rank x = i.val ↔ x = σ i := (ho i) ▸ p.inj.eq_iff
  ext x
  by_cases h : σ i ∈ S
  · rw [ite_eq_left ((mem_included ..).mpr h)]
    simp only [before,Set.mem_ofPred_eq,Set.mem_insert_iff]
    constructor
    · rintro ⟨hx,ht⟩
      by_cases hn : p.rank x = i.val
      · exact .inl ((he x).mp hn)
      · exact .inr ⟨hx,by omega⟩
    · rintro (rfl|⟨hx,ht⟩)
      · exact ⟨h,by rw [ho i]; omega⟩
      · exact ⟨hx,by omega⟩
  rw [ite_eq_right ((mem_included ..).not.mpr h)]
  simp only [before,Set.mem_ofPred_eq]
  exact and_congr_right (fun hx => by
    have hn := (he x).not.mpr (show x ≠ σ i from fun h' => h (h' ▸ hx))
    omega)

theorem before_all (ho : Ordered p σ) (S : Set (Fin m)) : before p S m = S :=
  Set.Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,rank_lt ho _⟩)

structure Packed (S : Set (Fin m)) (f : Fin m → Fin m) : Prop where
  valid : ∀ i : Fin m, i.val < S.ncard → f i ∈ S
  onto : ∀ x ∈ S, ∃ i : Fin m, i.val < S.ncard ∧ f i = x

theorem Packed.empty (m : ℕ) : Packed (∅ : Set (Fin m)) id := by
  exact ⟨by simp,fun _ h => False.elim h⟩

theorem Packed.add (h : Packed S f) (hx : x ∉ S) :
    Packed (insert x S) (Function.update f ⟨S.ncard,slots_lt hx⟩ x) := by
  have he := Set.ncard_insert_of_notMem hx
  let j : Fin m := ⟨S.ncard,slots_lt hx⟩
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases e : i = j
    · subst i; rw [Function.update_self]; exact .inl rfl
    have hn : i.val ≠ S.ncard := fun e' => e (Fin.ext e')
    rw [Function.update_of_ne e]
    exact .inr (h.valid _ (by omega))
  · rintro y (h'|hy)
    · exact ⟨j,by change S.ncard < _; omega,(Function.update_self ..).trans h'.symm⟩
    obtain ⟨i,hi,rfl⟩ := h.onto y hy
    exact ⟨i,by omega,Function.update_of_ne (show i ≠ j from fun e =>
      hi.ne (congrArg Fin.val e)) ..⟩

structure Sorted (p : Priority G) (S : Set (Fin m)) (f : Fin m → Fin m) : Prop where
  packed : Packed S f
  first : ∀ z : Fin m, z.val = 0 → S.Nonempty → p.First (f z) S

theorem Sorted.empty (p : Priority G) : Sorted p ∅ id :=
  ⟨Packed.empty _,fun _ _ h => by simp at h⟩

theorem Sorted.add (h : Sorted p S f) (hx : x ∉ S) (hl : ∀ y ∈ S, p.rank y < p.rank x) :
    Sorted p (insert x S) (Function.update f ⟨S.ncard,slots_lt hx⟩ x) := by
  refine ⟨h.packed.add hx,?_⟩
  intro z hz _
  by_cases hs : S.Nonempty
  · have hc := (Set.ncard_pos ..).mpr hs
    have he : z ≠ ⟨S.ncard,slots_lt hx⟩ := fun e => hc.ne
      (hz.symm.trans (congrArg Fin.val e))
    rw [Function.update_of_ne he]
    have hf := h.first z hz hs
    refine ⟨.inr hf.1,?_⟩
    rintro y (rfl|hy)
    · exact (hl _ hf.1).le
    · exact hf.2 _ hy
  have he := Set.not_nonempty_iff_eq_empty.mp hs
  subst S
  have hz' : z = ⟨(∅ : Set (Fin m)).ncard,slots_lt hx⟩ := Fin.ext (by simpa)
  rw [hz',Function.update_self]
  simp [Priority.First]

end Rank2.Internal.Cut

