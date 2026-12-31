import Rank2.Internal.Four

/-! Connectivity by closed sets. The same definitions are used for
rainbow triangles, edge forcing and the rooted protection graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {I : Type} {E F : I → I → Prop} {V S T U : Set I} {i j p : I}

def Stable (E : I → I → Prop) (V S : Set I) :=
  ∀ i ∈ S, ∀ j ∈ V, E i j → j ∈ S

def Spread (E : I → I → Prop) (V : Set I) :=
  ∀ S ⊆ V, S.Nonempty → Stable E V S → S = V

def group (E : I → I → Prop) (V : Set I) (i : I) :=
  {j | j ∈ V ∧ ∀ S ⊆ V, i ∈ S → Stable E V S → j ∈ S}

theorem Spread.mono (h : Spread E V) (hsub : ∀ i ∈ V, ∀ j ∈ V, E i j → F i j) :
    Spread F V := by
  intro S hs hn he
  exact h _ hs hn (fun i hi j hj hij => he i hi j hj (hsub i (hs hi) j hj hij))

theorem Spread.edge (h : Spread E V) (hs : S ⊆ V) (hn : S.Nonempty) (hne : S ≠ V) :
    ∃ i ∈ S, ∃ j ∈ V \ S, E i j := by
  by_contra! hh
  apply hne
  refine h S hs hn ?_
  intro i hi j hj he
  by_contra hj'
  exact hh i hi j ⟨hj,hj'⟩ he

theorem Spread.neighbor (h : Spread E V) (hi : i ∈ V) (hv : V.Nontrivial) :
    ∃ j ∈ V, j ≠ i ∧ E i j := by
  obtain ⟨p,hp,q,hq,he⟩ := h.edge (Set.singleton_subset_iff.mpr hi)
    (Set.singleton_nonempty i) (fun he => hv.not_subsingleton
      (by rw [← he]; exact Set.subsingleton_singleton))
  rw [Set.mem_singleton_iff.mp hp] at he
  exact ⟨q,hq.1,hq.2,he⟩

theorem Spread.all (h : Spread E V) (_hi : i ∈ V) : group E V i = V := by
  ext j
  exact ⟨fun h => h.1,fun hj => ⟨hj,fun S hs hi he => (h S hs ⟨_,hi⟩ he).symm ▸ hj⟩⟩

theorem group_sub (E : I → I → Prop) (V : Set I) (i : I) : group E V i ⊆ V :=
  fun _ h => h.1

theorem inside (E : I → I → Prop) (hi : i ∈ V) : i ∈ group E V i :=
  ⟨hi,fun _ _ h _ => h⟩

theorem group_stable (E : I → I → Prop) (V : Set I) (i : I) :
    Stable E V (group E V i) :=
  fun p hp q hq he => ⟨hq,fun S hs hi ha => ha p (hp.2 S hs hi ha) q hq he⟩

theorem Stable.outside (h : Stable E V S) (hi : i ∈ S) (hj : j ∈ V \ S) :
    ¬ E i j := fun he => hj.2 (h _ hi _ hj.1 he)

theorem Stable.diff (h : Stable E V S) (_hs : S ⊆ V)
    (he : ∀ i ∈ V, ∀ j ∈ V, E i j → E j i) : Stable E V (V \ S) :=
  fun _ hi _ hj hh => ⟨hj,fun ht => h.outside ht hi (he _ hi.1 _ hj hh)⟩

theorem not_spread (h : ¬Spread E V) :
    ∃ S ⊆ V, S.Nonempty ∧ Stable E V S ∧ S ≠ V := by
  unfold Spread at h
  push Not at h
  exact h

theorem group_trans (h : j ∈ group E V i) (g : p ∈ group E V j) : p ∈ group E V i :=
  g.2 _ (group_sub ..) h (group_stable E V i)

theorem group_symm (he : ∀ i ∈ V, ∀ j ∈ V, E i j → E j i)
    (hi : i ∈ V) (h : j ∈ group E V i) : i ∈ group E V j := by
  by_contra hn
  exact (h.2 _ Set.sdiff_subset ⟨hi,hn⟩
    ((group_stable E V j).diff (group_sub ..) he)).2 (inside _ h.1)

theorem group_any (h : ∀ i ∈ V, group E V i = V) : Spread E V := by
  rintro S hs ⟨i,hi⟩ he
  apply Set.Subset.antisymm hs
  intro j hj
  have hg : j ∈ group E V i := by rw [h i (hs hi)]; exact hj
  exact hg.2 S hs hi he

end Rank2.Internal.Star
