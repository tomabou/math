import Rank2.Internal.Reverse

/-! From the successful seed checks to the algebraic acceptance
theorem. No graph hypotheses are needed for this direction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {A : Mid m K}
    {V : Set (Fin m)} {i j p q k x y z : Fin m}

theorem Seeds.pal (h : Seeds W i j p q) (he : Match W i j p q x y) :
    InPalette (W i j) (diag (W p q)) (diag (W q p)) (W x y) := by
  rcases he with (hh|hh)|(hh|hh)
  · exact .inl (.inl hh.1)
  · exact .inr (.inl (hh.1.trans h.adj))
  · exact .inl (.inr (hh.1.trans h.scalar.1.eq))
  · exact .inr (.inr (hh.1.trans h.scalar.2.eq))

theorem Seeds.chain (h : Seeds W i j p q)
    (hg : ∀ x ∈ V, ∀ y ∈ V, block A x y = W x y)
    (hs : Spec W i j p q) (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Match W i j p q x y)
    (hc : Acyclic V (arrow W i j p q)) :
    Chain V (route A (W i j) (diag (W p q))) := by
  have hr (x) (hx : x ∈ V) (y) (hy : y ∈ V) :
      route A (W i j) (diag (W p q)) x y ↔ x ≠ y ∧ arrow W i j p q x y := by
    rw [route,Bright,hg x hx y hy,← h.scalar.1.eq]; rfl
  refine ⟨fun _ _ hh => hh.1 rfl,?_,?_⟩
  · intro x hx y hy he
    rw [hr _ hx _ hy,hr _ hy _ hx,and_iff_right he,and_iff_right (Ne.symm he)]
    exact h.total hs (ha x hx y hy he)
  · intro x hx y hy z hz he hf
    rw [hr _ hx _ hy] at he
    rw [hr _ hy _ hz] at hf
    rw [hr _ hx _ hz]
    have hn : x ≠ z := by
      rintro rfl
      exact (h.total hs (ha x hx y hy he.1)).mp he.2 hf.2
    exact ⟨hn,(h.total hs (ha x hx z hz hn)).mpr
      (fun hh => hc _ hx _ hy _ hz ⟨he.1,hf.1,hn.symm,he.2,hf.2,hh⟩)⟩

theorem Criteria.accept (h : Criteria W (leaves k) i j p q) (he : Seeds W i j p q)
    (hg : ∀ x ∈ leaves k, ∀ y ∈ leaves k, block A x y = W x y) : Accepted A k := by
  refine .inr (.inr ⟨W i j,diag (W p q),diag (W q p),he.unequal,h.spec,?_,
    he.chain hg h.spec h.pairs h.first,?_⟩)
  · intro x y hx hy hxy
    rw [hg x hx y hy]
    exact he.pal (h.pairs _ hx _ hy hxy)
  · rw [← he.adj]
    exact he.flip.chain hg (he.reverse h.spec)
      (fun _ hx _ hy e => (h.pairs _ hx _ hy e).flip) h.second

theorem no_color (u : Bool) (h : ∀ x ∈ leaves k, ∀ y ∈ leaves k, ¬Color W u x y)
    (hg : ∀ x ∈ leaves k, ∀ y ∈ leaves k, block A x y = W x y) : Accepted A k := by
  cases u
  · refine .inr (.inl ?_)
    intro x y hx hy _
    rw [hg x hx y hy,hg y hy x hx]
    exact no_blue (h x hx y hy)
  · refine .inl ?_
    intro x y hx hy
    rw [hg x hx y hy]
    exact (no_red (h x hx y hy)).1

end Rank2.Internal.Star
