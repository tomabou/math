import FastLDMI.Window.Session.Deposit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

/-! # One largest child and the union of its smaller siblings -/

def part (C : Finset V) (m : V → V) (i : V) :=
  C.filter fun j => m j = m i

@[simp] theorem mem : j ∈ part C m i ↔ j ∈ C ∧ m j = m i := by simp [part]

theorem same (e : m i = m j) : part C m i = part C m j := by simp [part,e]

theorem disjoint (e : m i ≠ m j) : Disjoint (part C m i) (part C m j) := by
  exact disjoint_left.mpr fun _ p q => e ((mem.mp p).2.symm.trans (mem.mp q).2)

theorem inside : part C m i ⊆ C := filter_subset _ _

theorem nonempty (h : i ∈ C) : i ∈ part C m i := mem.mpr ⟨h,rfl⟩

structure Major (C : Finset V) (m : V → V) (H : Finset V) : Prop where
  child : ∃ i ∈ C, part C m i = H
  best : ∀ i ∈ C, (part C m i).card ≤ H.card

namespace Major
variable (t : Major C m H)
include t

theorem subset : H ⊆ C := by obtain ⟨i,_,rfl⟩ := t.child; exact inside

theorem of_mem (p : i ∈ H) : part C m i = H := by
  obtain ⟨j,_,rfl⟩ := t.child
  exact same (mem.mp p).2

theorem stay (p : i ∈ C) (q : j ∈ C) (u : m i = m j) :
    i ∈ H ↔ j ∈ H := by
  obtain ⟨k,_,rfl⟩ := t.child
  simp [p,q,u]

theorem half (u : i ∈ C \ H) : 2*(part C m i).card ≤ C.card := by
  obtain ⟨p,w⟩ := mem_sdiff.mp u
  have e := t.best i p
  obtain ⟨j,_,rfl⟩ := t.child
  have h : m i ≠ m j := fun r => w (mem.mpr ⟨p,r⟩)
  have g : part C m i ∪ part C m j ⊆ C := union_subset inside inside
  have b := card_le_card g
  rw [card_union_of_disjoint (disjoint h)] at b
  omega

theorem width : (C \ H).card + H.card = C.card := card_sdiff_add_card_eq_card t.subset

theorem crosses (p : i ∈ C) (q : j ∈ C) (u : m i ≠ m j) :
    i ∈ C \ H ∨ j ∈ C \ H := by
  by_cases x : i ∈ H
  · have r : j ∉ H := by
      rw [← t.of_mem x]; exact fun y => u (mem.mp y).2.symm
    exact .inr (mem_sdiff.mpr ⟨q,r⟩)
  exact .inl (mem_sdiff.mpr ⟨p,x⟩)

end Major

end Crown

end
end FastLDMI.Gliding
