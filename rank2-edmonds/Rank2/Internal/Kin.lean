import Rank2.Internal.Gallai

/-! We use a maximal proper red module through a vertex, without
forming a quotient type. Two intersecting proper modules cannot
cover the graph because red and blue are both connected. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V S T : Set (Fin m)} {i j k p x y : Fin m} {u : Bool}

structure BothColors (W : Cells m K) (V : Set (Fin m)) : Prop extends Paint W V where
  size : V.Nontrivial
  spans : ∀ u, Spread (Color W u) V

structure Clan (W : Cells m K) (V S : Set (Fin m)) : Prop where
  sub : S ⊆ V
  proper : S ≠ V
  same : Same (Color W true) V S

def Kin (W : Cells m K) (V : Set (Fin m)) (i j : Fin m) :=
  ∃ S, Clan W V S ∧ i ∈ S ∧ j ∈ S

theorem Clan.outside (h : Clan W V S) : ∃ x ∈ V, x ∉ S := by
  by_contra! hn
  exact h.proper (Set.Subset.antisymm h.sub hn)

theorem Clan.both (h : Clan W V S) (hi : i ∈ S) (hj : j ∈ S) (hp : p ∈ V) (hn : p ∉ S) :
    Color W true i p ↔ Color W true j p :=
  ⟨h.same i hi j hj p ⟨hp,hn⟩,h.same j hj i hi p ⟨hp,hn⟩⟩

theorem Clan.union (h : Clan W V S) (g : Clan W V T)
    (hb : BothColors W V) (hj : j ∈ S) (hj' : j ∈ T) : Clan W V (S ∪ T) := by
  refine ⟨Set.union_subset h.sub g.sub,?_,?_⟩
  · intro he
    obtain ⟨p,hp,hp'⟩ := h.outside
    have hg : p ∈ T := (show p ∈ S ∪ T from he.symm ▸ hp).resolve_left hp'
    have hh (x) (hx : x ∈ T) (y) (hy : y ∈ V \ T) :
        Color W true x y ↔ Color W true j p := by
      have hs : y ∈ S := (show y ∈ S ∪ T from he.symm ▸ hy.1).resolve_right hy.2
      rw [g.both hx hg hy.1 hy.2,color_symm W true p y,h.both hs hj hp hp']
    by_cases hh' : Color W true j p
    · obtain ⟨x,hx,y,hy,hy'⟩ := (hb.spans false).edge g.sub ⟨j,hj'⟩ g.proper
      exact hy'.excludes (hb.proper _ (g.sub hx) _ hy.1) ((hh _ hx _ hy).mpr hh')
    · obtain ⟨x,hx,y,hy,hy'⟩ := (hb.spans true).edge g.sub ⟨j,hj'⟩ g.proper
      exact hh' ((hh _ hx _ hy).mp hy')
  · intro x hx y hy p hp
    have hh (z) (hz : z ∈ S ∪ T) : Color W true z p ↔ Color W true j p := by
      rcases hz with ha|ha
      · exact h.both ha hj hp.1 (fun e => hp.2 (.inl e))
      · exact g.both ha hj' hp.1 (fun e => hp.2 (.inr e))
    exact ((hh _ hx).trans (hh _ hy).symm).mp

theorem kin_refl (W : Cells m K) (hv : V.Nontrivial) (hi : i ∈ V) : Kin W V i i := by
  refine ⟨{i},⟨Set.singleton_subset_iff.mpr hi,?_,?_⟩,rfl,rfl⟩
  · intro he
    exact hv.not_subsingleton (by rw [← he]; exact Set.subsingleton_singleton)
  · rintro x hx y hy z _ hh
    rwa [Set.subsingleton_singleton hx hy] at hh

theorem Kin.symm (h : Kin W V i j) : Kin W V j i := by
  obtain ⟨S,hs,hi,hj⟩ := h; exact ⟨S,hs,hj,hi⟩

theorem Kin.trans (h : Kin W V i j) (hb : BothColors W V) (g : Kin W V j k) :
    Kin W V i k := by
  obtain ⟨S,hs,hi,hj⟩ := h
  obtain ⟨T,ht,hj',hk⟩ := g
  exact ⟨S∪T,hs.union ht hb hj hj',.inl hi,.inr hk⟩

theorem Kin.left (h : Kin W V i j) : i ∈ V := by
  obtain ⟨_,hs,hi,_⟩ := h; exact hs.sub hi

theorem Kin.right (h : Kin W V i j) : j ∈ V := h.symm.left

theorem Kin.red (h : Kin W V i j) (hp : p ∈ V) (hn : ¬Kin W V i p) :
    Color W true i p ↔ Color W true j p := by
  obtain ⟨S,hs,hi,hj⟩ := h
  exact hs.both hi hj hp (fun e => hn ⟨_,hs,hi,e⟩)

theorem BothColors.gray (h : BothColors W V) (hi : i ∈ V) (hj : j ∈ V) (he : Gray W i j) :
    Kin W V i j := by
  have g := h.toPaint.three
  have hp : group (Gray W) V i ≠ V := by
    intro h₀
    have hh : Spread (Gray W) V := by
      apply group_any
      intro x hx
      have hx' : x ∈ group (Gray W) V i := h₀.symm ▸ hx
      have he' := group_symm g.r hi hx'
      exact Set.Subset.antisymm (group_sub ..) (fun _ hy => group_trans he' (h₀.symm ▸ hy))
    exact g.gallai h.size (h.spans true) (h.spans false) hh
  exact ⟨_,⟨group_sub ..,hp,g.same hi⟩,inside _ hi,
    group_stable _ _ _ _ (inside _ hi) _ hj he⟩

theorem BothColors.cross (h : BothColors W V) (hi : i ∈ V) (hj : j ∈ V)
    (hn : ¬Kin W V i j) (hc : ¬Color W u i j) : Color W (!u) i j := by
  by_contra he
  apply hn
  apply h.gray hi hj
  cases u
  · exact ⟨he,hc⟩
  · exact ⟨hc,he⟩

theorem Kin.other (h : Kin W V i j) (hb : BothColors W V) (hp : p ∈ V)
    (hn : ¬Kin W V i p) (hc : Color W u i p) : Color W u j p := by
  cases u
  · exact hb.cross h.right hp (fun hg => hn (h.trans hb hg))
      (fun hh => hc.excludes (hb.proper _ h.left _ hp) ((h.red hp hn).mpr hh))
  · exact (h.red hp hn).mp hc

end Rank2.Internal.Star
