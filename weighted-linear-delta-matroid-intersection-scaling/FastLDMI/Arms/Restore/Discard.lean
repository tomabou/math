import FastLDMI.Arms.Restore.Stage

/-! # Removing inactive parts

A regular selection touching an inactive block would touch a first
one in the order of the selected blocks. A radical of its selected
axes, lying in its hyperplane, would be a radical of the entire selection.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

variable {I : Type} {M : I → Site V K} {A : Finset I}

theorem discard (c : Network h C s M A) (w : Whole h q)
    (m : ∀ j ∈ t, dark M A j)
    (l : ∀ j ∈ q ∪ t, dark M A j → ∀ i ∈ A, (M i).off (C j))
    (e : Reg C (q ∪ t)) : ∀ j ∈ q, dark M A j := by
  classical
  intro j y i k n
  let R := A.filter (fun a => (q ∩ (M a).zone).Nonempty)
  have hit : i ∈ R := mem_filter.mpr ⟨k,j,mem_inter.mpr ⟨y,n⟩⟩
  obtain ⟨a,b,t'⟩ := (c.restrict (filter_subset _ _)).source ⟨_,hit⟩
  obtain ⟨v,p⟩ := mem_filter.mp b
  have u := c.active _ v
  have o := c.clean.broken (inter_subset_right.trans (c.sub _ v)) (w.meet u.whole) p
  obtain ⟨x,g,z⟩ := o.pole (M a).normal
  have h := Site.Active.inside inter_subset_right g
  refine z (funext (e x ⟨g.1.1.mono (inter_subset_left.trans subset_union_left),?_⟩))
  intro r r'
  by_cases d : dark M A r
  · exact (l _ r' d _ v).silent h
  have f := (mem_union.mp r').resolve_right (fun y => d (m _ y))
  unfold dark at d
  push Not at d
  obtain ⟨b,j,q⟩ := d
  by_cases a' : b = a
  · subst b
    exact g.1.2 _ (mem_inter.mpr ⟨f,q⟩)
  have a₁ : b ∈ R := mem_filter.mpr ⟨j,r,mem_inter.mpr ⟨f,q⟩⟩
  exact (c.orth _ v _ j (Ne.symm a')).missed (fun y => t' _ a₁ ⟨a',y⟩) h q

theorem discard_subset (c : Network h C s M A) (w : Whole h q)
    (m : ∀ j ∈ t, dark M A j)
    (l : ∀ j ∈ q ∪ t, dark M A j → ∀ i ∈ A, (M i).off (C j))
    (e : Reg C (q ∪ t)) : Disjoint q (A.biUnion (fun i => (M i).zone)) := by
  refine disjoint_left.mpr (fun i z y => ?_)
  obtain ⟨k,j,h⟩ := mem_biUnion.mp y
  exact discard c w m l e i z k j h

end FastLDMI.Arms.Restore
