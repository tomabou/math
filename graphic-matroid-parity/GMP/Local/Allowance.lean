import GMP.Local.Partition

/-!
# A single remaining slot at the complementary level

A child using this slot may be the one containing the query.
In that case it blocks all candidates away from the descent path.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

noncomputable def directSlots (i : ℕ) (Q : UMP.Selection m) (f : ℕ) :=
  (h.original Q).filter fun x => h.exposedHere i x ∧ h.level x + f = h.day i

noncomputable def childSlots (i : ℕ) (Q : UMP.Selection m) (f : ℕ) :=
  (h.children i).filter fun j => h.base j + f < h.day i ∧ h.day i ≤ h.target j Q + f

theorem raw_subset (hi : h.family.keep k i) (Q : UMP.Selection m) (f : ℕ) :
    h.directSlots i Q f ⊆ (h.exposedEdges i (h.support ∅ Q).real).biUnion
      (h.ends (h.day i - f)) := by
  intro x mx
  obtain ⟨m,direct,level⟩ := mem_filter.mp mx
  obtain ⟨p,present,b,rfl⟩ := h.original_iff.mp m
  have line := (h.endpoint hi.1 p b).mpr direct.1
  have edge : h.pairName p ∈ h.exposedEdges i (h.support ∅ Q).real := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ present,(h.endpoint hi.1 p false).mp line,
      (h.endpoint hi.1 p true).mp line,?_⟩
    intro j mj mjl _
    have hj := (h.mem_children.mp mj).1.1
    exact direct.2 _ mj ((h.endpoint hj p b).mp ((h.endpoint hj p false).mpr mjl))
  have eq : h.day i - f = h.level (.inl (p,b)) := by omega
  refine mem_biUnion.mpr ⟨_,edge,?_⟩
  cases b <;> simp [ends,pairName,eq]

theorem raw_cost (hi : h.family.keep k i) (Q : UMP.Selection m) (f : ℕ) :
    ((h.directSlots i Q f).card : ℤ) ≤
    ∑ e ∈ h.exposedEdges i (h.support ∅ Q).real, h.pulse i (h.day i - f) e := by
  have le := (card_le_card (h.raw_subset hi Q f)).trans card_biUnion_le
  have cast := Int.ofNat_le.mpr le
  push_cast at cast
  exact cast.trans (sum_le_sum (fun _ m => h.toll hi _ m))

theorem child_cost (i : ℕ) (Q : UMP.Selection m) (f : ℕ) :
    ((h.childSlots i Q f).card : ℤ) ≤
      ∑ j ∈ h.children i, h.gainAt i (h.day i - f) Q j := by
  rw [childSlots,← sum_boole]
  apply sum_le_sum
  intro j _
  split
  · unfold gainAt FoldPrice.gain FoldPrice.tick
    split_ifs <;> omega
  exact h.gain_nonneg _ _ _ _

theorem slot_allowance (w : h.Witness i Q) (high : h.target i Q < f)
    (upper : f ≤ h.day i) :
    (h.directSlots i Q f).card + (h.childSlots i Q f).card ≤ 1 := by
  obtain ⟨_,_,_,p⟩ := w.paid
  have cap : h.gainAt i (h.day i - f) Q i ≤ 1 := by
    unfold gainAt FoldPrice.gain FoldPrice.tick
    split_ifs <;> omega
  rw [h.fold w.keep p] at cap
  have le := (add_le_add (h.raw_cost w.keep Q f) (h.child_cost i Q f)).trans cap
  omega

end GMP.Panels.FrozenChart
