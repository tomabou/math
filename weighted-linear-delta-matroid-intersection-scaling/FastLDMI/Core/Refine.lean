import FastLDMI.Core.Split
import FastLDMI.Core.Physical

/-!
# Induction over pair-preserving pieces, before and after a pivot

Combining pieces need not preserve nonsingularity. The induction
principle requires nonsingularity only at leaves, in the original
matrix. This distinction is important for the fixed-price argument.
-/
open Finset LDMI
open scoped symmDiff
namespace FastLDMI

section Blocks

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Mat V K} {s t c : Finset V} {p : V → V}

omit [DecidableEq V] in
theorem reg_block (hr : Reg A s) (h : c ⊆ s)
    (cut : ∀ i ∈ s, i ∉ c → ∀ j ∈ c, A i j = 0) : Reg A c := by
  intro v hv
  apply hr
  refine ⟨hv.1.mono h, ?_⟩
  intro i hi
  by_cases e : i ∈ c
  · exact hv.2 i e
  · exact mv_vanish hv.1 (cut i hi e)

open Pf
open scoped Classical

/-- Admissible cuts that actually split a masked block. -/
private def Divides (p : V → V) (t s : Finset V) (A : Mat V K) :=
  ∃ (q : Cuts V) (c : Finset V), Reg (masked A q) s ∧
    (∀ u ∈ q, Paired p (u \ t)) ∧ c ∈ q ∧ (s ∩ c).Nonempty ∧ (s \ c).Nonempty

private theorem split_or_done (a : Alt A) (hp : Paired p (s \ t))
    {q : Cuts V} (hc : ∀ u ∈ q, Paired p (u \ t)) (hr : Reg (masked A q) s) :
    Divides p t s A ∨ (Reg A s ∧ ((s ∩ t).card = 0 ∨ (s ∩ t).card = 2)) := by
  by_cases h : ∃ c ∈ q, (s ∩ c).Nonempty ∧ (s \ c).Nonempty
  · obtain ⟨c,hc',hin,hout⟩ := h
    exact Or.inl ⟨q,c,hr,hc,hc',hin,hout⟩
  have r : Reg A s := by
    apply hr.congr
    intro i hi j hj
    have ok : same q i j := by
      intro c hq
      exact ⟨fun hx => by
        by_contra hy
        exact h ⟨c,hq,⟨i,mem_inter.mpr ⟨hi,hx⟩⟩,⟨j,mem_sdiff.mpr ⟨hj,hy⟩⟩⟩,
        fun hy => by
          by_contra hx
          exact h ⟨c,hq,⟨j,mem_inter.mpr ⟨hj,hy⟩⟩,⟨i,mem_sdiff.mpr ⟨hi,hx⟩⟩⟩⟩
    rw [masked, if_pos ok]
  by_cases many : 2 < (s ∩ t).card
  · obtain ⟨q',r',⟨c,hc'⟩,good⟩ := split_mask a r hp many
    obtain ⟨lt,⟨i,hi⟩,_⟩ := good c hc'
    obtain ⟨j,hj,hn⟩ := not_subset.mp lt.2
    exact Or.inl ⟨q',c,r',fun u hu => (good u hu).2.2,hc',
      ⟨i,mem_inter.mpr ⟨lt.1 hi,hi⟩⟩,⟨j,mem_sdiff.mpr ⟨hj,hn⟩⟩⟩
  have k := card_sdiff_add_card_inter s t
  have e := hp.even
  have g := r.even a
  exact Or.inr ⟨r,by omega⟩


/-- The noncancelling decomposition, formulated as a closure principle. -/
theorem paired_refine (a : Alt A) (hr : Reg A s)
    (hp : Paired p (s \ t)) {P : Finset V → Prop}
    (leaf : ∀ u ⊆ s, Paired p (u \ t) → Reg A u →
        (u ∩ t).card = 0 ∨ (u ∩ t).card = 2 → P u)
    (combine : ∀ u v, Disjoint u v → P u → P v → P (u ∪ v)) : P s := by
  suffices go : ∀ u ⊆ s, Paired p (u \ t) → ∀ q : Cuts V,
      (∀ z ∈ q, Paired p (z \ t)) → Reg (masked A q) u → P u from
    go s Subset.rfl hp ∅ (by simp) (by simpa)
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro sub pu q cq reg
    rcases split_or_done a pu cq reg with div | ⟨ru,ku⟩
    · obtain ⟨b,c,r,hb,bc,⟨i,hi⟩,⟨j,hj⟩⟩ := div
      have pl : Paired p ((u ∩ c) \ t) := by
        rw [show (u ∩ c) \ t = (u \ t) ∩ (c \ t) by ext; grind]
        exact pu.inter (hb c bc)
      have pr : Paired p ((u \ c) \ t) := by
        rw [show (u \ c) \ t = (u \ t) \ (c \ t) by ext; grind]
        exact pu.sdiff (hb c bc)
      have sl : u ∩ c ⊂ u := ⟨inter_subset_left,fun h =>
        (mem_sdiff.mp hj).2 (mem_inter.mp (h (mem_sdiff.mp hj).1)).2⟩
      have sr : u \ c ⊂ u := ⟨sdiff_subset,fun h =>
        (mem_sdiff.mp (h (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2⟩
      have rl : Reg (masked A b) (u ∩ c) := by
        apply reg_block r sl.1
        intro x hx nx y hy
        refine if_neg fun e => nx (mem_inter.mpr ⟨hx,?_⟩)
        exact (e c bc).mpr (mem_inter.mp hy).2
      have rr : Reg (masked A b) (u \ c) := by
        apply reg_block r sr.1
        intro x hx nx y hy
        refine if_neg fun e => nx (mem_sdiff.mpr ⟨hx,?_⟩)
        exact fun h => (mem_sdiff.mp hy).2 ((e c bc).mp h)
      have fin := combine _ _ (show Disjoint (u ∩ c) (u \ c) by grind)
        (ih _ sl (sl.1.trans sub) pl b hb rl) (ih _ sr (sr.1.trans sub) pr b hb rr)
      rwa [show (u ∩ c) ∪ (u \ c) = u by ext; grind] at fin
    · exact leaf u sub pu ru ku

end Blocks

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] {A B : Mat (Axes T I) K} {t u : Finset T} {d e : Finset I}

/-- The paired cover of the refinement is exactly the two-copy cover. -/
theorem refine_axes (a : Alt A) (hr : Reg A (axes t d))
    {P : Finset T → Finset I → Prop}
    (leaf : ∀ v ⊆ t, ∀ f ⊆ d, Reg A (axes v f) →
      v.card = 0 ∨ v.card = 2 → P v f)
    (combine : ∀ v w f g, Disjoint v w → Disjoint f g →
      P v f → P w g → P (v ∪ w) (f ∪ g)) : P t d := by
  let Q := fun s : Finset (Axes T I) => ∃ v f, s = axes v f ∧ P v f
  have ok : Q (axes t d) := by
    refine paired_refine a hr (paired_axes t d) ?_ ?_
    · intro s sub h r small
      obtain ⟨v,f,rfl⟩ := axes_of_paired h
      rw [terminal_card] at small
      obtain ⟨sv,sf⟩ := axes_subset.mp sub
      exact ⟨v,f,rfl,leaf v sv f sf r small⟩
    · rintro _ _ h ⟨v,f,rfl,pv⟩ ⟨w,g,rfl,pw⟩
      obtain ⟨h₁,h₂⟩ := axes_disjoint.mp h
      exact ⟨_,_,(axes_union ..).symm,combine v w f g h₁ h₂ pv pw⟩
  obtain ⟨v,f,eq,pv⟩ := ok
  have l := axes_subset.mp eq.le
  have r := axes_subset.mp eq.ge
  rwa [Subset.antisymm l.1 r.1, Subset.antisymm l.2 r.2]

/-- Two regular selections differ by a regular selection in the chart
obtained by principal pivot. -/
theorem pivot_exchange (a : Alt A) (b : Alt B) (p : Pivot A (axes t d) B) :
    Reg B (axes u e) ↔ Reg A (axes (t ∆ u) (d ∆ e)) := by
  rw [p.reg a b,axes_symmDiff]

end FastLDMI
