import FastLDMI.Blocking.Width

/-! The effective number of physical choices represented by a paired set. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c b : C} {k j : ℕ} {x y : U} {P T S : Finset U}
    {R : Records U K} {rows : U → Word V K}

def choices (l : Ladder C U) (P : Finset U) (c : C) :=
  (range (l.depth c)).filter fun k => l.atStep c k ∈ P

def heads (l : Ladder C U) (P : Finset U) (c : C) :=
  (l.choices P c).image (l.atStep c)

theorem heads_mem (bc : c ∈ l.blocks) :
    x ∈ l.heads P c ↔ ∃ k, l.Stage c k ∧ l.atStep c k ∈ P ∧ l.atStep c k = x := by
  simp [heads,choices,Stage,bc,and_assoc]

theorem Wiring.union_heads (w : l.Wiring R rows) (P : Finset U) :
    l.blocks.biUnion (l.heads P) = P ∩ l.q.X := by
  ext x
  rw [mem_biUnion,mem_inter]
  constructor
  · rintro ⟨c,u,h⟩
    obtain ⟨k,m,v,rfl⟩ := (heads_mem u).mp h
    exact ⟨v,w.whereX m⟩
  rintro ⟨px,h⟩
  obtain ⟨c,k,m,rfl⟩ := w.allX _ h
  exact ⟨c,m.1,(heads_mem m.1).mpr ⟨k,m,px,rfl⟩⟩

theorem Wiring.heads_length (w : l.Wiring R rows) (P : Finset U) (bc : c ∈ l.blocks) :
    (l.heads P c).card = l.span P c := by
  apply card_image_of_injOn
  intro i hi j hj e
  exact (w.apartX ⟨bc,mem_range.mp (mem_filter.mp hi).1⟩
    ⟨bc,mem_range.mp (mem_filter.mp hj).1⟩ e).2

theorem Wiring.heads_apart (w : l.Wiring R rows) (P : Finset U) :
    (l.blocks : Set C).PairwiseDisjoint (l.heads P) := by
  intro i hi j hj ne
  rw [Function.onFun,disjoint_left]
  intro x m u
  obtain ⟨k,s,_,rfl⟩ := (heads_mem hi).mp m
  obtain ⟨r,t,_,e⟩ := (heads_mem hj).mp u
  exact ne (w.apartX s t e.symm).1

theorem Wiring.length (w : l.Wiring R rows) (P : Finset U) :
    (P ∩ l.q.X).card = ∑ c ∈ l.blocks, l.span P c := by
  rw [← w.union_heads,card_biUnion (w.heads_apart P)]
  exact sum_congr rfl fun _ bc => w.heads_length P bc

theorem Wiring.count (w : l.Wiring R rows) (p : Paired R.m P) (sub : P ⊆ R.E)
    (c : l.q.Selected P) : P.card = 4*∑ i ∈ l.blocks, l.span P i := by
  rw [w.toMap.count p sub c,w.length]

end FastLDMI.Blocking.Ladder
