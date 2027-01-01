import FastLDMI.Numeric.Prune

/-!
# The number of positions removed by an individual movement

A selected position is erased either by contracting an incident edge or by
suppressing a degree-two position with no terminals. Independence makes
the first charge injective. The choice below is only a counting proof.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} [DecidableEq V] {B C : Tree T V} {U : Finset T}
  {P Q : Finset V} {order : List V}

theorem hit_zero {v : V} (h : ¬ B.Clean v) :
    ∃ e ∈ B.zeroEdges, B.touches v e := by
  by_contra no
  apply h
  intro e he
  obtain ⟨m,t⟩ := (B.mem_incident _ _).mp he
  exact Nat.pos_of_ne_zero (fun z => no ⟨e,mem_filter.mpr ⟨m,z⟩,t⟩)

theorem Independent.hit_count (ind : B.Independent P) (sub : Q ⊆ P)
    (all : ∀ v ∈ Q, ¬ B.Clean v) :
    Q.card ≤ B.zeroEdges.card := by
  classical
  let f (v : V) := if h : ¬ B.Clean v then Classical.choose (hit_zero h) else v
  have spec (v : V) (hv : v ∈ Q) : f v ∈ B.zeroEdges ∧ B.touches v (f v) := by
    simp only [f,dif_pos (all _ hv)]
    exact Classical.choose_spec (hit_zero (all _ hv))
  apply card_le_card_of_injOn f (fun v hv => (spec _ hv).1)
  intro v hv w hw eq
  have m := (mem_filter.mp (spec _ hv).1).1
  have tv := (spec _ hv).2
  have tw := (spec _ hw).2
  rw [← eq] at tw
  have vp := sub hv
  have wp := sub hw
  have ne := ind _ m
  unfold touches at tv tw
  grind

theorem Normalized.individual (q : B.Normalized C U order)
    (sub : P ⊆ B.verts) (ind : B.Independent P)
    (empty : ∀ v ∈ P, B.Clean v → B.Vacant U v) :
    C.verts.card + P.card ≤ B.verts.card := by
  classical
  let H := P.filter B.Clean
  let J := P.filter fun v => ¬B.Clean v
  let D := B.collapseAll order
  have parts : H.card + J.card = P.card := card_filter_add_card_filter_not B.Clean
  have first : J.card ≤ B.zeroEdges.card :=
    ind.hit_count (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have removed : H ⊆ D.verts \ C.verts := by
    intro v hv
    obtain ⟨p,h⟩ := mem_filter.mp hv
    obtain ⟨m,e,n⟩ := q.collapse.keep _ (sub p) h
    refine mem_sdiff.mpr ⟨m,fun k => ((q.prune.verts _).mp k).2 (q.all _) ?_⟩
    unfold Vacant degree
    rw [e,n]
    exact empty _ p h
  have second := card_le_card removed
  rw [card_sdiff_of_subset q.prune.subset] at second
  have total := q.collapse.count q.old q.all
  have le := card_le_card q.prune.subset
  omega

end FastLDMI.Numeric.Tree
