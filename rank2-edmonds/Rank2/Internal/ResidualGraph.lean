import Rank2.Internal.Kosaraju

/-! A single residual digraph suffices for every layer of the cut
refinement. Its nontrivial edges stay inside sibling classes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {C S T R : Set V} {f l : V → V} {i j x y : V}

theorem Central.group [Finite V] {R : Set V} (h : Central G i j R)
    (hg : Group G i j R C) : Central G i j C := by
  by_cases hh : Strong G i j R
  · have he := Set.Subset.antisymm hg.sub (hg.maximal _ Set.Subset.rfl hg.sub hh)
    rwa [he]
  unfold Strong at hh
  push Not at hh
  obtain ⟨S,hs,he,h₁,h₂⟩ := hh
  have ht := Set.union_sdiff_cancel hs
  have h' : Central G i j (S ∪ (R \ S)) := by rw [ht]; exact h
  have hlt : S.ncard < R.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hs,h₂⟩)
  have hrt : (R \ S).ncard < R.ncard := by
    obtain ⟨x,hx⟩ := h₁
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
      ⟨x,hs hx,fun hh => hh.2 hx⟩)
  rcases hg.fixed.side (S := S) (T := R \ S) (by rw [ht]; exact hg.sub) he with hl|hr
  · exact (h'.left he).group ⟨hl,hg.ne,hg.fixed,fun _ hu => hg.maximal _ (hu.trans hs)⟩
  · exact (h'.right he).group ⟨hr,hg.ne,hg.fixed,fun _ hu =>
      hg.maximal _ (hu.trans Set.sdiff_subset)⟩
termination_by R.ncard

def graph (p : Priority G) (f : V → V) (x y : V) :=
  x ≠ p.root ∧ y ≠ p.root ∧ f x = f y ∧ ¬G.Fits (f x) (p.parent (f x)) x y

theorem graph.edge (hx : x ∈ child (body p) f i) (hy : y ∈ child (body p) f i) :
    graph p f x y ↔ ¬G.Fits i (p.parent i) x y := by
  have hx' : x ≠ p.root := hx.1
  have hy' : y ≠ p.root := hy.1
  simp [graph,hx',hy',hx.2,hy.2]

theorem graph.closed (p : Priority G) (f : V → V) (i : V) :
    Scc.Closed (graph p f) (child (body p) f i) := by
  intro x hx y he
  exact ⟨he.2.1,he.2.2.1.symm.trans hx.2⟩

theorem graph.strong (hc : C ⊆ child (body p) f i) :
    Strong G i (p.parent i) C ↔ Scc.Tight (graph p f) C := by
  constructor
  · intro h S hs hi hn
    have he : Seal G i (p.parent i) S (C \ S) := by
      intro u hu v hv
      by_contra he
      exact hv.2 (hi _ hu _ hv.1 ((edge (hc (hs hu)) (hc hv.1)).mpr he))
    have he' := (h _ hs he).resolve_left hn.ne_empty
    rw [he']
  · intro h S hs he
    by_cases hn : S.Nonempty
    · right
      apply Set.Subset.antisymm hs
      apply h _ hs _ hn
      intro u hu v hv hed
      by_contra hv'
      exact ((edge (hc (hs hu)) (hc hv)).mp hed) (he _ hu _ ⟨hv,hv'⟩)
    · exact .inl (Set.not_nonempty_iff_eq_empty.mp hn)

theorem graph.group (hc : C ⊆ child (body p) f i) (hn : C.Nonempty)
    (hf : Scc.Full (graph p f) C) : Group G i (p.parent i) (child (body p) f i) C :=
  ⟨hc,hn,(strong hc).mpr hf.tight,
    fun _ hu he ht => hf.maximal _ he ((strong hu).mp ht)⟩

theorem graph.full (hg : Group G i (p.parent i) (child (body p) f i) C) :
    Scc.Full (graph p f) C := by
  obtain ⟨x,hx⟩ := hg.ne
  refine ⟨(strong hg.sub).mp hg.fixed,?_⟩
  intro U hu ht
  have hs := ht.restrict (closed p f i) (hu hx) (hg.sub hx)
  exact hg.maximal U hs hu ((strong hs).mpr ht)

namespace Scc.Tight

variable {E : V → V → Prop}

theorem overlap (h : Tight E S) (ht : Tight E T) (hx : x ∈ S) (hy : x ∈ T) :
    Tight E (S ∪ T) := by
  intro U hu hi hn
  have hs (V' : Set V) (hv : V' ⊆ S ∪ T) (ht : Tight E V') (hne : (U ∩ V').Nonempty) :
      V' ⊆ U := by
    have he : Inside E V' (U ∩ V') :=
      fun _ ha _ hb hed => ⟨hi _ ha.1 _ (hv hb) hed,hb⟩
    exact (ht _ Set.inter_subset_right he hne).trans Set.inter_subset_left
  have h₁ := hs S Set.subset_union_left h
  have h₂ := hs T Set.subset_union_right ht
  obtain ⟨u,hv⟩ := hn
  have hm : x ∈ U := (hu hv).elim (fun ha => h₁ ⟨u,hv,ha⟩ hx) (fun ha => h₂ ⟨u,hv,ha⟩ hy)
  exact Set.union_subset (h₁ ⟨x,hm,hx⟩) (h₂ ⟨x,hm,hy⟩)

end Scc.Tight

theorem Scc.Full.unique {E : V → V → Prop} (h : Full E S) (ht : Full E T)
    (hx : x ∈ S) (hy : x ∈ T) : S = T := by
  have he := h.tight.overlap ht.tight hx hy
  exact Set.Subset.antisymm
    (Set.subset_union_left.trans (ht.maximal _ Set.subset_union_right he))
    (Set.subset_union_right.trans (h.maximal _ Set.subset_union_left he))

end Rank2.Internal.Cut

