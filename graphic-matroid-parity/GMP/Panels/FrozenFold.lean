import GMP.Panels.FrozenInside
import GMP.Panels.InnerSum
import GMP.Panels.FoldPrice

/-!
# The level budget on a recorded cut

Subtract the equations on its direct children. All remaining
auxiliary pairs contribute zero, as do the matching contacts.
Thus no elimination of zero-width layers is needed in this count.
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

open FoldPrice

def pulse (i f : ℕ) (e : Node n m × Node n m) :=
  tick (h.day i) f (h.level e.1) + tick (h.day i) f (h.level e.2)

def gainAt (i f : ℕ) (Q : UMP.Selection m) (j : ℕ) :=
  gain (h.day i) f (h.base j) (h.target j Q)

theorem pulse_zero (hi : h.family.keep k i) (m : h.direct i e.1 e.2)
    (zero : h.prices.slack e = 0) : h.pulse i u e = 0 := by
  have eq := h.direct_level hi m
  rw [Prod.mk.eta,zero] at eq
  exact complementary (by omega)

theorem pulse_real (hi : h.family.keep k i) (m : h.direct i e.1 e.2)
    (one : h.prices.slack e = 1) : h.pulse i u e =
      (if u = h.level e.1 then 1 else 0) + (if u = h.level e.2 then 1 else 0) := by
  have eq := h.direct_level hi m
  rw [Prod.mk.eta,one] at eq
  exact FoldPrice.paid (by omega)

theorem child_sum (p : h.paid i Q M x) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (f : ℕ) :
    (∑ e ∈ UMP.Frozen.interior (h.members j) M, h.pulse i f e) + h.gainAt i f Q j =
      (∑ e ∈ UMP.Frozen.interior (h.members j) (h.support ∅ Q).real, h.pulse i f e) +
      ∑ e ∈ UMP.Frozen.interior (h.members j) t.dummy, h.pulse i f e := by
  have eq := p.conservation (h.pos hj) sub (h.split hj.1).1 (h.split_cross hj.1)
    (fun z => tick (h.day i) f z.toNat)
  have exp : exposed (h.members j) (h.tip j,h.bud j) = h.tip j :=
    ite_eq_left (h.split hj.1).2.1
  dsimp only at eq
  rw [h.tip_height hj,exp] at eq
  simp only [h.price_level,Int.toNat_natCast] at eq
  exact eq

theorem fold (hi : h.family.keep k i) (p : h.paid i Q M x) (f : ℕ) :
    h.gainAt i f Q i =
      (∑ e ∈ h.exposedEdges i (h.support ∅ Q).real, h.pulse i f e) +
      ∑ j ∈ h.children i, h.gainAt i f Q j := by
  have all := h.child_sum p hi Subset.rfl f
  have kids := sum_congr (rfl : h.children i = _) (fun j m => h.child_sum p
    (h.mem_children.mp m).1 (h.mem_children.mp m).2.1.1 f)
  rw [sum_add_distrib,sum_add_distrib] at kids
  have no : (∑ e ∈ h.exposedEdges i M, h.pulse i f e) = 0 := by
    apply sum_eq_zero
    intro e m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact h.pulse_zero hi b (p.exact e a)
  have dum : (∑ e ∈ h.exposedEdges i t.dummy, h.pulse i f e) = 0 := by
    apply sum_eq_zero
    intro e m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact h.pulse_zero hi b (p.admissible.dummy_levels e a)
  rw [h.interior_sum i M,h.interior_sum i (h.support ∅ Q).real,
    h.interior_sum i t.dummy,no,dum] at all
  omega

end GMP.Panels.FrozenChart
