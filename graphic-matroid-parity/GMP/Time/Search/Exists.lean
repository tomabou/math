import GMP.Time.Search.NoPast

/-!
# The physical reports have the required meaning

This module instantiates the semantic contact graph used by the
ordered dispatcher. The graph reads the two-unit codes on permanent
positions, and only the block comparison uses a current name.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic Position

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s : State V Bit} {M : V → V → Bit} {p : V → Code V} {id : V → ℕ}
  {i j k a b : ℕ} {x y : Position} {u v : V}

def entries (c : Config V) (s : State V Bit) (M : V → V → Bit) (p : V → Code V)
    (x y : Position) :=
  ∃ u v, c.model.vl s (level x) (slot x) = some u ∧
    c.model.vl s (level y) (slot y) = some v ∧ value M (p u) (p v) ≠ 0

def contacts (c : Config V) (s : State V Bit) (M : V → V → Bit) (p : V → Code V)
    (id : V → ℕ) : Contacts ℕ where
  edge := entries c s M p
  block x := ((c.model.vl s (level x) (slot x)).map (id ∘ s.block)).getD 0

def touch (c : Config V) (s : State V Bit) (M : V → V → Bit) (p : V → Code V)
    (x : Position) (j : ℕ) :=
  ∃ u v, c.model.vl s (level x) (slot x) = some u ∧
    (c.model (F := Bit)).input j = some v ∧ value M (p u) (unit v) ≠ 0

theorem block_of_slot (h : c.model.vl s (level x) (slot x) = some u) :
    (contacts c s M p id).block x = id (s.block u) := by
  simp [contacts,h]

theorem actual (chart : Chart c M s p) (inj : Function.Injective id)
    (e : c.model.Edge s a i b j) :
    (contacts c s M p id).edge (atSlot a i) (atSlot b j) ∧
    (contacts c s M p id).block (atSlot a i) ≠ (contacts c s M p id).block (atSlot b j) := by
  obtain ⟨_,u,v,hu,hv,hit,sep⟩ := e
  have ne : s.block u ≠ s.block v := bne_iff_ne.mp sep
  refine ⟨⟨u,v,hu,hv,?_⟩,?_⟩
  · rw [chart.sound ne,bit_ne]
    exact edge_iff.mp hit
  rw [block_of_slot hu,block_of_slot hv]
  exact fun h => ne (inj h)

theorem entry_symm (e : entries c s M p x y) : entries c s M p y x := by
  obtain ⟨u,v,hu,hv,hit⟩ := e
  exact ⟨v,u,hv,hu,by rwa [value_symm]⟩

theorem separated (chart : Chart c M s p) (lt : y ≤ x) (e : entries c s M p x y)
    (sep : (contacts c s M p id).block x ≠ (contacts c s M p id).block y) :
    c.model.Edge s (level x) (slot x) (level y) (slot y) := by
  obtain ⟨u,v,hu,hv,hit⟩ := e
  rw [block_of_slot hu,block_of_slot hv] at sep
  have ne : s.block u ≠ s.block v := fun e => sep (congrArg id e)
  rw [chart.sound ne,bit_ne] at hit
  exact ⟨level_mono lt,u,v,hu,hv,edge_iff.mpr hit,bne_iff_ne.mpr ne⟩

theorem Chart.represents (chart : Chart c M s p) (inj : Function.Injective id) :
    Ordered.Represents c.model s (contacts c s M p id) := by
  refine ⟨fun _ _ _ _ => actual chart inj,?_⟩
  intro x y e sep
  rcases le_total y x with h|h
  · rw [max_eq_left h,min_eq_right h]
    exact separated chart h e sep
  · rw [max_eq_right h,min_eq_left h]
    exact separated chart h (entry_symm e) (Ne.symm sep)

theorem Chart.touched (chart : Chart c M s p) (core : c.Core s)
    (e : c.model.Free s k i j) : touch c s M p (atSlot k i) j := by
  obtain ⟨u,v,hu,hv,un,hit⟩ := e
  refine ⟨u,v,hu,hv,?_⟩
  rw [chart.unseen core (core.ord.slots _ _ _ hu).1 un,bit_ne]
  exact edge_iff.mp hit

theorem Chart.physical (chart : Chart c M s p) (core : c.Core s)
    (e : c.model.Free s k i j) (assigned : touch c s M p x j) :
    c.model.Free s (level x) (slot x) j := by
  obtain ⟨_,v,_,hv,un,_⟩ := e
  obtain ⟨u,w,hu,hw,hit⟩ := assigned
  obtain rfl := Option.some.inj (hv.symm.trans hw)
  rw [chart.unseen core (core.ord.slots _ _ _ hu).1 un,bit_ne] at hit
  exact ⟨u,v,hu,hv,un,edge_iff.mpr hit⟩

end GMP.Search.Physical

