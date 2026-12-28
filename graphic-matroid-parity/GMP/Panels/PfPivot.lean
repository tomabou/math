import GMP.Panels.PfShape

/-!
# Exact test on the unfactored support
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

open UMP.Augment UMP.Dictionary
open scoped symmDiff

theorem touched_eq (s Q : UMP.Selection m) : touched s (s ∆ Q) = Q := by
  ext x
  simp only [touched,mem_union,mem_sdiff,mem_symmDiff]
  tauto

theorem band_eq (Q : UMP.Selection m) : band t s (s ∆ Q) = h.surface Q := by
  ext x
  rw [mem_band,h.surface_iff,touched_eq]
  simp only [eq_comm (b := x)]

set_option maxHeartbeats 600000 in
theorem pivot_square (sub : D ⊆ h.roots)
    (size : 2 * (s ∆ Q).card + (h.roots \ D).card = n) :
    Pf.value t (h.support D Q).vertices ≠ 0 ↔ Completed G.matrix (s ∆ Q) (h.roots \ D) := by
  obtain ⟨ps,history⟩ := h.log
  have init : Starts h.initial (embed m n (2*m+n+1)) (chartAt G.matrix s (2*m+n)) := by
    rw [chartAt_eq h.initial]
    exact starts_padded h.initial
  have hr := history.chain.realizes init
  have sw : h.roots \ D ⊆ h.roots := sdiff_subset
  let e := Fintype.equivOfCardEq ((UMP.Dictionary.dimensions (t := s ∆ Q) h.initial sw).mpr size)
  have inj := history.chain.separate.names embed_injective
  let L := place inj (UMP.Dictionary.view e (side ps))
  have bi := (history_core _ h.ok).bi
  have cols := (chart_sides hr bi inj e).2
  have all : L.vertices = (h.support D Q).vertices := by
    have orig : L.vertices = band t s (s ∆ Q) ∪
        (h.roots \ (h.roots \ D)).image (unitRow m (2*m+n)) := history.band_vertices e
    rw [orig,h.band_eq,Finset.sdiff_sdiff_eq_self sub]
    rfl
  rw [← all, ← Pf.det bi cols]
  exact hr.exchange_iff e sw

theorem pivot (sub : D ⊆ h.roots) :
    Pf.value t (h.support D Q).vertices ≠ 0 ↔ Completed G.matrix (s ∆ Q) (h.roots \ D) :=
  ⟨fun nz => (h.pivot_square sub (h.full_dimensions sub nz)).mp nz,
   fun c => (h.pivot_square sub c.2).mpr c⟩

theorem pivot_ok (sub : D ⊆ h.roots) :
    Pf.value t (h.support D Q).vertices ≠ 0 ↔ PivotOK h.initial (s ∆ Q) (h.roots \ D) := by
  rw [pivot_iff,and_iff_right sdiff_subset,h.pivot sub]

end GMP.Panels.FrozenChart
