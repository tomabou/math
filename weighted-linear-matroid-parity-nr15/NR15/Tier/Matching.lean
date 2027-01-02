import NR15.Tier.Capacity

/-!
Dummy pairs are used only in a proof. A matching of basis axes
missing r presents the functional evaluating at r, up to a scalar.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype R]
  {A : I × Bool → R → F} {s : Finset I} {t : Finset R}
  {r u : R} {i : I}

structure Pair (A : I × Bool → R → F) (i : I) (r u : R) : Prop where
  diff : r ≠ u
  side : ∃ b : Bool, A (i,b) = axis F r ∧ A (i,!b) = axis F u

def Pure (A : I × Bool → R → F) (i : I) := ∃ r u, Pair A i r u

def Dense (A : I × Bool → R → F) : Prop := ∀ r u, r ≠ u → ∃ i, Pair A i r u

omit [DecidableEq I] [Fintype R] in
theorem Pair.symm (h : Pair A i r u) : Pair A i u r := by
  obtain ⟨b,e,g⟩ := h.side
  exact ⟨h.diff.symm,!b,g,by simpa using e⟩

structure Matching (A : I × Bool → R → F) (s : Finset I) (t : Finset R) : Prop where
  size : 2 * s.card = t.card
  pure : ∀ i ∈ s, Pure A i
  hits : ∀ j ∈ t, ∃ i ∈ s, ∃ b, A (i,b) = axis F j
  inside : ∀ i ∈ s, ∀ b, ∃ j ∈ t, A (i,b) = axis F j

omit [DecidableEq I] [Fintype R] in
theorem Matching.avoid (p : Matching A s t) (n : r ∉ t) :
    ∀ i ∈ s, ∀ b, A (i,b) r = 0 := by
  intro i hi b
  obtain ⟨j,hj,e⟩ := p.inside i hi b
  have g : r ≠ j := fun g => n (g.symm ▸ hj)
  simp [e,axis,g]

omit [Fintype R] in
theorem Matching.adjoin (p : Matching A s t) (q : Pair A i r u)
    (n : r ∉ t) (m : u ∉ t) : Matching A (insert i s) (insert r (insert u t)) := by
  obtain ⟨b,l,g⟩ := q.side
  have a : i ∉ s := by
    intro e
    have z := p.avoid n i e b
    simp [l,axis] at z
  have v : r ∉ insert u t := by simp [n,q.diff]
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem a,card_insert_of_notMem v,card_insert_of_notMem m]
    have := p.size
    omega
  · intro j hj
    rcases mem_insert.mp hj with rfl | e
    · exact ⟨_,_,q⟩
    · exact p.pure _ e
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨i,mem_insert_self ..,b,l⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨i,mem_insert_self ..,!b,g⟩
    obtain ⟨j,hj,c,d⟩ := p.hits x h
    exact ⟨j,mem_insert_of_mem hj,c,d⟩
  · intro j hj c
    rcases mem_insert.mp hj with rfl|h
    · by_cases e : c = b
      · exact ⟨r,mem_insert_self ..,e.symm ▸ l⟩
      · have f : c = !b := by cases c <;> cases b <;> simp_all
        exact ⟨u,mem_insert_of_mem (mem_insert_self ..),f.symm ▸ g⟩
    obtain ⟨x,hx,d⟩ := p.inside j h c
    exact ⟨x,mem_insert_of_mem (mem_insert_of_mem hx),d⟩

omit [Fintype R] in
theorem Dense.pack (dense : Dense A) (t : Finset R) (even : t.card % 2 = 0) :
    ∃ s, Matching A s t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases n : t = ∅
    · exact ⟨∅, by subst t; constructor <;> simp⟩
    obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr n
    have g := card_erase_add_one hr
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (t.erase r).card by omega)
    obtain ⟨i,q⟩ := dense r u (ne_of_mem_of_not_mem hu (notMem_erase _ _)).symm
    have f := card_erase_add_one hu
    obtain ⟨s,p⟩ := ih ((t.erase r).erase u)
      ((erase_ssubset hu).trans (erase_ssubset hr)) (by omega)
    have m : r ∉ (t.erase r).erase u := by simp
    exact ⟨insert i s, by
      simpa only [insert_erase hu,insert_erase hr] using p.adjoin q m (notMem_erase _ _)⟩

theorem axis_span {P : Submodule F (R → F)}
    (h : ∀ r, axis F r ∈ P) : ⊤ ≤ P := by
  intro x _
  have e : x = ∑ i, x i • axis F i := by
    ext i
    exact (embed_at (f := id) Function.injective_id x i).symm
  rw [e]
  exact P.sum_mem (fun j _ => P.smul_mem _ (h j))

omit [DecidableEq I] in
theorem Matching.dual (h : Matching A s (univ.erase r)) (v : R → F) :
    row A s v ≠ 0 ↔ v r ≠ 0 := by
  have card : 2*s.card + 1 = Fintype.card R := by
    rw [h.size,card_erase_add_one (mem_univ _),card_univ]
  have basis : row A s (axis F r) ≠ 0 := by
    let g : Option (↥s × Bool) → R → F := fun j => Option.elim j (axis F r) (chosen A s)
    have span : ⊤ ≤ Submodule.span F (Set.range g) := by
      apply axis_span
      intro j
      by_cases e : j = r
      · exact Submodule.subset_span ⟨none, by rw [e]; rfl⟩
      obtain ⟨i,hi,b,d⟩ := h.hits j (mem_erase.mpr ⟨e,mem_univ _⟩)
      exact Submodule.subset_span ⟨some (⟨i,hi⟩,b), d⟩
    have independent := linearIndependent_of_top_le_span_of_card_eq_finrank span
      (by simpa [finrank_pi,mul_comm] using card)
    rw [row_ne, and_iff_right card]
    exact linearIndependent_option.mp independent
  have at_axis (j : R) : row A s (axis F j) = if j = r then row A s (axis F r) else 0 := by
    by_cases e : j = r
    · simp [e]
    obtain ⟨i,hi,b,d⟩ := h.hits j (mem_erase.mpr ⟨e,mem_univ _⟩)
    rw [ite_eq_right e,← d,row_kill _ _ hi]
  have e : v = ∑ i, v i • axis F i := by
    ext i
    exact (embed_at (f := id) Function.injective_id v i).symm
  conv => lhs; lhs; rw [e]
  rw [map_sum,sum_eq_single r]
  · simp [basis]
  · intro j _ n
    rw [map_smul,at_axis j,ite_eq_right n,smul_zero]
  · simp

end NR15.Tier.Exterior
