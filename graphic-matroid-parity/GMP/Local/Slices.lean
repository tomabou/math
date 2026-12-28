import GMP.Local.Normalized
import GMP.Local.Separation
import GMP.Panels.ZoneProjection

/-!
# Uniform support of the local cofactor and restriction of a signal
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

def Lit (Q : UMP.Selection m) := ∀ i, h.family.keep k i → h.Bright i Q

theorem lit_of_exact (d : h.Exact D Q) (reg : Pf.value t (h.support D Q).vertices ≠ 0) :
    h.Lit Q := by
  intro i hi
  have sub : h.zone i Q ⊆ (h.support D Q).vertices := by
    rw [h.zone_eq hi.1 d.1]
    exact inter_subset_right
  rw [(d.replaceable hi).step _ Pf.Piece.refl sub] at reg
  obtain ⟨x,_,nz⟩ := exists_ne_zero_of_sum_ne_zero reg
  exact ⟨hi,x,(mul_ne_zero_iff.mp nz).1⟩

theorem limit_support (nz : h.limitTo j C x ≠ 0) : x ∈ h.members j ∧ C x ≠ 0 := by
  simpa [limitTo] using nz

theorem limit_inside (v : h.InsideSignal i Q C) (j : ℕ) :
    h.InsideSignal j Q (h.limitTo j C) := by
  intro x nz
  have pair := h.limit_support nz
  exact mem_inter.mpr ⟨pair.1,(mem_inter.mp (v _ pair.2)).2⟩

theorem under_limit (low : h.Under u C) (j : ℕ) : h.Under u (h.limitTo j C) :=
  fun x n => low x (h.limit_support n).2

theorem limit_weight (v : h.InsideSignal i Q C) (nz : h.limitTo j C x ≠ 0) :
    x ∈ h.zone j Q := h.limit_inside v j x nz

theorem separate_child (hi : h.family.keep k i) (mj : j ∈ h.children i)
    (mx : x ∈ h.members j) (my : y ∈ h.members i) (no : y ∉ h.members j)
    (edge : Adj t.A x y) : h.day i ≤ h.level x + h.level y := by
  apply h.grade_contact hi _ edge
  refine ⟨(h.mem_children.mp mj).2.1.1 mx,my,?_⟩
  intro u mu hit
  by_cases e : u = j
  · exact e.symm ▸ no
  exact (disjoint_left.mp (h.child_disjoint mu mj e) hit mx).elim

theorem restrict_eq (v : h.InsideSignal i Q C)
    (zero : ∀ y, y ∈ h.members i → y ∉ h.members j → Adj t.A x y → C y = 0) :
    face t (h.limitTo j C) x = face t C x := by
  apply sum_congr rfl
  intro y _
  by_cases mem : y ∈ h.members j
  · rw [limitTo,ite_eq_left mem]
  rw [limitTo,ite_eq_right mem,mul_zero]
  by_cases ne : C y = 0
  · rw [ne,mul_zero]
  have p : Pf.contact t x y = 0 := Physical.zero
    (fun edge => ne (zero y (mem_inter.mp (v y ne)).1 mem edge))
  rw [p,zero_mul]

end GMP.Panels.FrozenChart
