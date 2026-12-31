import Rank2.Internal.Shell
import Rank2.Internal.Stitch

/-! The parent of every layer representative is present in the
reduced instance. Therefore all children can be expanded in any
order using the original parent itself as marker. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {P Q R S T U : Set V} {B : V → Set V} {r t x y i j : V}
    {D : Set V → Prop}

theorem Composes.grow (h : Composes G D) (hs : G.Split P) (he : G.edge i j)
    (hi : i ∈ P) (hj : j ∉ P) (hi' : i ∈ Q) (hj' : j ∈ Q)
    (hd : D (insert j P)) (hq : D Q) : D (P ∪ Q) := by
  have hdis : Disjoint P (Q \ P) :=
    Set.disjoint_left.mpr fun _ hu hv => hv.2 hu
  have hb : G.Between P (Q \ P) := Web.Between.mono hs Set.Subset.rfl (fun _ hv => hv.2)
  have hh := h.join hdis hi ⟨hj',hj⟩ he hb hd
    (h.mono (Set.insert_subset hi' Set.sdiff_subset) hq)
  refine h.mono ?_ hh
  rintro u (hu|hu)
  · exact .inl hu
  by_cases hv : u ∈ P
  · exact .inl hv
  · exact .inr ⟨hu,hv⟩

theorem Shell.increase [Finite V] (h : Shell p i j P R B) (hc : Composes G D)
    (hr : D (rim i j R)) (hb : ∀ x ∈ R, D (insert (p.parent x) (B x))) :
    D (insert j P) := by
  have all (S : Set V) (hs : S ⊆ R) : D (expand B S ∪ rim i j R) := by
    induction S, Set.toFinite S using Set.Finite.induction_on with
    | empty =>
      have he : expand B ∅ = ∅ := by ext x; simp [Cut.expand]
      rw [he,Set.empty_union]
      exact hr
    | @insert u S hu _ ih =>
      have hx : u ∈ R := hs (.inl rfl)
      have hh := ih (fun _ hv => hs (.inr hv))
      have hb' := h.layer.base _ hx
      have he : expand B (insert u S) = B u ∪ expand B S := by
        ext x; simp [Cut.expand]
      rw [he,Set.union_assoc]
      exact hc.grow (h.layer.split _ hx) hb'.edge hb'.mem hb'.outside
        (.inr (.inr (.inr hx))) (.inr (h.parent hx)) (hb _ hx) hh
  apply hc.mono _ (all R Set.Subset.rfl)
  rintro u (rfl|hu)
  · exact .inr (.inl rfl)
  by_cases he : u = i
  · exact .inr (.inr (.inl he))
  · exact .inl (h.layer.cover ⟨hu,he⟩)

theorem Shell.parts [Finite V] (h : Shell p i j P R B) (hc : Composes G D)
    (ha : ∀ C, Group G i j R C → Central G i j C → Atomic G (rim i j C) → D (rim i j C))
    (hb : ∀ x ∈ R, D (insert (p.parent x) (B x))) : D (insert j P) :=
  h.increase hc (h.central.parts hc ha) hb

variable {K : Type} [Field K] {m : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}

theorem composes (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)) :
    Composes (web (Rect.normal a C b) (alternates hl ha)) (Vacant a C b) := by
  refine ⟨fun _ h => h.mono ‹_›,?_,?_⟩
  · intro i j he
    apply Local.vanishes_pair hl (i := i) (j := j)
    all_goals simp [rim,Support.all]; try tauto
  · intro S T i j hd hi hj he hb hs ht
    exact (stitch_iff hl ha hd hi hj he hb).mpr ⟨hs,ht⟩

end Rank2.Internal.Cut

