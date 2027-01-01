import FastLDMI.Arms.Site

/-! # A chordless directed cycle, by an extremal argument

A smallest subset with no source loses this property upon deletion
of each vertex. Thus each vertex is the unique predecessor of
another. Counting gives both directions of uniqueness.
-/
open Finset
namespace FastLDMI.Arms

variable {I : Type} {R : I → I → Prop} {s : Finset I} {i j k : I}

structure Circuit (R : I → I → Prop) (s : Finset I) : Prop where
  ne : s.Nonempty
  incoming : ∀ j ∈ s, ∃! i, i ∈ s ∧ R i j
  outgoing : ∀ i ∈ s, ∃! j, j ∈ s ∧ R i j

theorem Circuit.reverse (c : Circuit R s) : Circuit (fun i j => R j i) s :=
  ⟨c.ne,c.outgoing,c.incoming⟩

theorem Circuit.extract (ne : s.Nonempty) (m : ∀ j ∈ s, ∃ i ∈ s, R i j)
    (ir : ∀ i ∈ s, ¬R i i) :
    ∃ t ⊆ s, Circuit R t := by
  classical
  let F := s.powerset.filter (fun t => t.Nonempty ∧ ∀ j ∈ t, ∃ i ∈ t, R i j)
  have start : s ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,m⟩
  obtain ⟨t,b,least⟩ := F.exists_min_image card ⟨_,start⟩
  obtain ⟨b₁,v,u⟩ := mem_filter.mp b
  have sub := mem_powerset.mp b₁
  have next (i : I) : ∃ j, i ∈ t → j ∈ t ∧ R i j ∧ ∀ k ∈ t, R k j → k = i := by
    by_cases h : i ∈ t
    · have q : (t.erase i).Nonempty := by
        obtain ⟨k,n,g⟩ := u i h
        exact ⟨k,mem_erase.mpr ⟨fun z => ir _ (sub h) (z ▸ g),n⟩⟩
      have bad : ¬∀ j ∈ t.erase i, ∃ k ∈ t.erase i, R k j := by
        intro p
        have ok : t.erase i ∈ F := mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset ..).trans sub),q,p⟩
        exact (card_lt_card (erase_ssubset h)).not_ge (least _ ok)
      push Not at bad
      obtain ⟨j,n,z⟩ := bad
      have only (k) (w : k ∈ t) (e : R k j) : k = i := by
        by_contra e'; exact z _ (mem_erase.mpr ⟨e',w⟩) e
      have j₀ := (mem_erase.mp n).2
      obtain ⟨k,w,e⟩ := u j j₀
      exact ⟨j,fun _ => ⟨j₀,only k w e ▸ e,only⟩⟩
    exact ⟨i,fun a => (h a).elim⟩
  choose f h using next
  have inj : Set.InjOn f ↑t := by
    intro i hi j hj eq
    exact (h j hj).2.2 i hi (eq ▸ (h i hi).2.1)
  have onto : t.image f = t := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i k => (h i k).1) (card_image_of_injOn inj).ge
  have unique (i) (a : i ∈ t) (j) (b : j ∈ t) (e : R i j) : j = f i := by
    obtain ⟨k,z,rfl⟩ := mem_image.mp (show j ∈ t.image f by rwa [onto])
    exact congrArg f ((h k z).2.2 i a e).symm
  refine ⟨t,sub,v,?_,?_⟩
  · intro j b
    obtain ⟨i,a,e⟩ := u j b
    exact ⟨i,⟨a,e⟩,fun k n => inj n.1 a ((unique k n.1 j b n.2).symm.trans
      (unique i a j b e))⟩
  intro i a
  exact ⟨f i,⟨(h i a).1,(h i a).2.1⟩,fun j n => unique i a j n.1 n.2⟩

end FastLDMI.Arms
