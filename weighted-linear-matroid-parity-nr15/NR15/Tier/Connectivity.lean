import NR15.Tier.Cross

/-! Dummy pairs join all ordinary pairs into a connected instance. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype R]
  {A : I × Bool → R → F} {d : Finset I} {r u v : R} {i j : I} {key : Label I → ℤ}

omit [DecidableEq I] in
theorem Packed.third (p : Packed A) (r u : R) : ∃ v, v ≠ r ∧ v ≠ u := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((univ.erase r).erase u).card by
    have a := card_erase_add_one (mem_univ r)
    rw [card_univ] at a
    have b := p.size
    by_cases e : u = r
    · subst u
      rw [erase_eq_of_notMem (notMem_erase _ _)]
      omega
    · have := card_erase_add_one (mem_erase.mpr ⟨e,mem_univ _⟩ : u ∈ univ.erase r)
      omega)
  exact ⟨v,(mem_erase.mp (mem_erase.mp hv).2).1,(mem_erase.mp hv).1⟩

theorem Quiet.spread (q : Quiet A key d) (p : Packed A)
    (hi : i ∈ d) (a : Pair A i r u) (b : Pair A j r v) : j ∈ d := by
  by_cases n : u = v
  · subst v
    obtain ⟨t,m,w⟩ := p.third r u
    obtain ⟨k,c⟩ := p.dense r t m.symm
    exact q.carries p (q.carries p hi a c w.symm) c b w
  · exact q.carries p hi a b n

theorem Quiet.dummies (q : Quiet A key d) (p : Packed A) (alive : d.Nonempty)
    (j : I) (pure : Pure A j) : j ∈ d := by
  obtain ⟨z,hz⟩ := alive
  obtain ⟨r,u,det⟩ := p.detect z
  obtain ⟨s,h⟩ := p.missing u
  obtain ⟨i,hi,hs,_⟩ := q.cross p hz det h
  obtain ⟨r,u,a⟩ := h.pure i hs
  obtain ⟨x,y,b⟩ := pure
  by_cases e : x = r
  · subst x
    exact q.spread p hi a b
  obtain ⟨k,c⟩ := p.dense r x (Ne.symm e)
  exact q.spread p (q.spread p hi a c) c.symm b

variable [Fintype I]

theorem Packed.links (p : Packed A) (key : Label I → ℤ) : Linked A key := by
  intro d ne proper
  by_contra! q
  have first : Quiet A key d := q
  have second : Quiet A key (univ \ d) := by
    intro x y
    have h := sum_sdiff (f := fun i => (standard A key).val i x y) (subset_univ d)
    change (standard A key).amount _ x y + (standard A key).amount d x y =
      (standard A key).amount univ x y at h
    rwa [zero,first x y,add_zero] at h
  have alive : (univ \ d).Nonempty := by
    by_contra a
    exact proper (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp a)))
  obtain ⟨i,hi⟩ := ne
  obtain ⟨r,u,_⟩ := p.detect i
  obtain ⟨v,m,_⟩ := p.third r u
  obtain ⟨j,b⟩ := p.dense r v m.symm
  have g : Pure A j := ⟨_,_,b⟩
  exact (mem_sdiff.mp (second.dummies p alive j g)).2 (first.dummies p ⟨i,hi⟩ j g)

theorem Packed.full (p : Packed A) : Function.Surjective (extend (F := F) A) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply axis_span
  intro r
  obtain ⟨v,n,_⟩ := p.third r r
  obtain ⟨i,q⟩ := p.dense r v n.symm
  obtain ⟨b,e,_⟩ := q.side
  exact ⟨axis F (i,b),by rw [extend_axis,e]⟩

end NR15.Tier.Exterior
