import GMP.Panels.FrozenOutside

/-!
# The complete two-unit budget on one date
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

theorem bud_toll (hi : h.family.keep k i) (p : h.paid i Q M x)
    (m : j ∈ h.children i) :
    ((h.buds Q (h.target i Q) j).card : ℤ) + h.reserve i Q j ≤ h.gainAt i (h.target i Q) Q j := by
  rw [buds]
  by_cases d : h.used Q j ∧ h.target i Q = h.level (h.bud j)
  · have price := h.incoming hi m (h.assigned hi p m d.2)
    have lt := h.ceiling hi p m
    have eq : h.target i Q + h.base j = h.day i := by omega
    have off : ¬h.reaches i Q j := fun a => by have := a.2; omega
    rw [ite_eq_left d,card_singleton,Nat.cast_one,reserve,ite_eq_right off,add_zero]
    exact FoldPrice.bud d.1 eq
  rw [ite_eq_right d,card_empty,Nat.cast_zero,zero_add,reserve]
  split
  · exact le_rfl
  · exact h.gain_nonneg _ _ _ _

theorem budget (hi : h.family.keep k i) (p : h.paid i Q M x) :
    ((h.tokens i Q).card : ℤ) + (∑ j ∈ h.children i, h.reserve i Q j) ≤
      h.gainAt i (h.target i Q) Q i := by
  let E := h.exposedEdges i (h.support ∅ Q).real
  let J := h.children i
  let f := h.target i Q
  have count : (h.tokens i Q).card ≤ (∑ e ∈ E, (h.ends f e).card) +
      ∑ j ∈ J, (h.buds Q f j).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)
  have cast := Int.ofNat_le.mpr count
  push_cast at cast
  rw [h.fold hi p f]
  apply le_trans (add_le_add_left cast _)
  rw [add_assoc,← sum_add_distrib]
  exact add_le_add (sum_le_sum (fun _ m => h.toll hi f m))
    (sum_le_sum (fun _ m => h.bud_toll hi p m))

namespace Witness

variable {h} (w : h.Witness i Q)
include w

theorem two : (h.tokens i Q).card ≤ 2 := by
  obtain ⟨_,_,_,p⟩ := w.paid
  have a := h.budget w.keep p
  have le : h.gainAt i (h.target i Q) Q i ≤ 2 := FoldPrice.bound
  have ok := sum_nonneg (s := h.children i) (fun j _ => h.held i Q j)
  omega

theorem saturated (m : j ∈ h.children i) (eq : h.reaches i Q j) :
    h.tokens i Q = ∅ ∧ (∀ u ∈ h.children i, h.reaches i Q u → u = j) := by
  obtain ⟨_,_,_,p⟩ := w.paid
  have le : h.gainAt i (h.target i Q) Q i ≤ h.reserve i Q j := by
    rw [reserve,ite_eq_left eq,gainAt,gainAt,← eq.2]
    exact FoldPrice.saturated eq.1 (h.ceiling w.keep p m)
  have a := (h.budget w.keep p).trans le
  rw [← add_sum_erase _ _ m] at a
  have pos := sum_nonneg (s := (h.children i).erase j) (fun u _ => h.held i Q u)
  refine ⟨card_eq_zero.mp (by omega),?_⟩
  intro u mu same
  by_contra no
  have cost : 0 < h.reserve i Q u := by
    rw [reserve,ite_eq_left same,← same.2]
    exact FoldPrice.last same.1 (h.ceiling w.keep p mu)
  have ge : h.reserve i Q u ≤ ∑ a ∈ (h.children i).erase j, h.reserve i Q a :=
    single_le_sum (fun a _ => h.held i Q a) (mem_erase.mpr ⟨no,mu⟩)
  omega

end Witness
end GMP.Panels.FrozenChart
