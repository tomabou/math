import GMP.Local.Lower

/-!
# Preservation of the price test

If a label starts outside a child, the only way that a correction
can enter it is from its bud. At the relevant price that bud is
too high. Thus no reversal of the contractions is necessary.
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

theorem grade_contact (hi : h.family.keep k i) (d : h.direct i x y)
    (edge : Adj t.A x y) : h.day i ≤ h.level x + h.level y := by
  rcases edge with l|r
  · have ge := h.feasible' _ _ l
    rw [h.direct_level hi d] at ge
    omega
  have ge := h.feasible' _ _ r
  rw [h.direct_level hi (h.direct_symm d)] at ge
  omega

theorem still_outside (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (hit : Adj t.A e.1 x) (ne : y ≠ e.2) (adj : Adj t.A e.1 y)
    (d : h.direct i x z) (low : h.level x + h.level z < h.day i) :
    h.direct i y z := by
  have my := h.descent hi me d.1 hit ne adj
  refine ⟨my.1,d.2.1,?_⟩
  intro j mj inside mz
  have hj := (h.mem_children.mp mj).1
  have tip := h.guarded.closed e me _ (h.frame.date.member hj.1) y inside adj
  have out : x ∉ h.members j := fun yes => d.2.2 j mj yes mz
  have eq := (h.outside_tip hj tip out hit ⟨e,me,rfl⟩).2
  have price := h.incoming hi mj (eq ▸ d.1)
  have small := (h.range hj.1 mz).2.1
  rw [← eq] at price
  omega

def ShortOf (h : FrozenChart G s t k a) (i : ℕ) (E : SignalSpace n m) (z : Node n m) :=
  z ∈ h.members i ∧ ∀ y, E y ≠ 0 → h.direct i z y ∧ h.level z + h.level y < h.day i

theorem short_closed (hi : h.family.keep k i) (E : SignalSpace n m) :
    Local.Closed t (h.ShortOf i E) := by
  intro e me x mem hit y ne adj
  obtain ⟨my,le⟩ := h.descent hi me mem.1 hit ne adj
  refine ⟨my,fun z nz => ?_⟩
  obtain ⟨d,low⟩ := mem.2 z nz
  exact ⟨h.still_outside hi me hit ne adj d low,by omega⟩

theorem no_contact (hi : h.family.keep k i) (ok : h.ShortOf i E x) :
    face t E x = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases off : E y = 0
  · exact mul_eq_zero_of_right _ off
  obtain ⟨d,lo⟩ := ok.2 y off
  exact mul_eq_zero_of_left (Physical.zero (fun edge => lo.not_ge (h.grade_contact hi d edge))) _

theorem no_meeting (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (ok : h.ShortOf i E x) (kill : h.Killed E) :
    glyph (h.code x) ⬝ᵥ (h.K0 *ᵥ h.coefficients E) = 0 := by
  have live : h.Carrier E := fun y nz => h.carried hi.1 (ok.2 y nz).1.2.1
  obtain ⟨C,l,k,eq,supp⟩ := h.represented run (h.short_closed hi E) ok
    (fun _ mem => h.carried hi.1 mem.1)
  rw [← eq,← h.bilinear run l k live kill]
  apply sum_eq_zero
  intro y _
  by_cases off : C y = 0
  · exact mul_eq_zero_of_left off _
  exact mul_eq_zero_of_right _ (h.no_contact hi (supp y off))

end GMP.Panels.FrozenChart
