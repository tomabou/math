import GMP.Local.Slices
import GMP.Panels.ActualPermission

/-!
# Nonzero exits at every occupied cut of a realized exchange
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

structure Illuminated (Q : UMP.Selection m) : Prop where
  lit : h.Lit Q
  exits : ∀ i, h.family.keep k i → h.used Q i → ∃ x, (h.visible i Q).coeff x ≠ 0

theorem light (d : h.Exact D Q) (reg : Pf.value t (h.support D Q).vertices ≠ 0) :
    h.Illuminated Q := by
  refine ⟨h.lit_of_exact d reg,?_⟩
  intro i hi used
  have sub : h.zone i Q ⊆ (h.support D Q).vertices := by
    rw [h.zone_eq hi.1 d.1]
    exact inter_subset_right
  rw [(d.replaceable hi).step _ Pf.Piece.refl sub] at reg
  obtain ⟨x,_,nz⟩ := exists_ne_zero_of_sum_ne_zero reg
  obtain ⟨active,hit⟩ := mul_ne_zero_iff.mp nz
  refine ⟨x,h.visible_iff.mpr ⟨active,?_⟩⟩
  intro tip
  rw [Pf.expand (history_core _ h.ok).bi (mem_insert_self _ _)] at hit
  obtain ⟨y,m,on⟩ := exists_ne_zero_of_sum_ne_zero hit
  have edge := Physical.bit_ne.mp (mul_ne_zero_iff.mp on).1
  obtain ⟨diff,here⟩ := mem_erase.mp m
  obtain ⟨inside,out⟩ := mem_sdiff.mp ((mem_insert.mp here).resolve_left diff)
  have absent : y ∉ h.members i := fun my => out (by
    rw [h.zone_eq hi.1 d.1]
    exact mem_inter.mpr ⟨my,inside⟩)
  obtain ⟨lev,mem,_⟩ := h.projection active
  have e := (h.outside_tip hi (mem_inter.mp mem).1 absent edge tip).1
  exact (show h.base i < h.target i Q from used).ne ((congrArg h.level e.symm).trans lev)

theorem enter_equal (hi : h.family.keep k i) (m : j ∈ h.children i)
    (on : (h.visible i Q).coeff x ≠ 0) :
    x ∈ h.members j ↔ h.reaches i Q j := by
  obtain ⟨nz,nt⟩ := h.visible_iff.mp on
  refine ⟨fun mx => ?_,h.occupied_child hi nz nt m⟩
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  exact ⟨h.occupied hj (h.propagate hi hj sub.1 nz mx) nt,h.inherited hi hj sub.1 mx nz⟩

theorem child_forced (w : h.Witness i Q) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (on : (h.visible i Q).coeff x ≠ 0)
    (used : h.used Q j) (eq : h.target j Q = h.target i Q) : x ∈ h.members j := by
  by_cases other : h.members i ⊆ h.members j
  · exact other ((h.visible i Q).located _ on)
  exact (h.deep_link w hj ⟨sub,other⟩).forced used eq x on

end GMP.Panels.FrozenChart
