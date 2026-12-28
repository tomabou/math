import GMP.Panels.FrozenCap
import GMP.Panels.PfExtract

/-!
# Extracting a tight matching at every descendant of a working shell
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

structure Witness (i : ℕ) (Q : UMP.Selection m) : Prop where
  keep : h.family.keep k i
  term : ∃ z ∈ h.zone i Q, h.level z = h.target i Q ∧
    ∃ T, OnSupport t ((h.zone i Q).erase z) T

theorem witness (hi : h.family.keep k i) (nz : h.projected i Q x ≠ 0) :
    h.Witness i Q := by
  obtain ⟨eq,m,on⟩ := h.projection nz
  exact ⟨hi,x,m,eq,(Pf.exposed on).2⟩

theorem local_inter (sub : h.members j ⊆ h.members i) :
    h.members j ∩ h.zone i Q = h.zone j Q := by
  rw [zone,zone,← inter_assoc,inter_eq_left.mpr sub]

variable {h}

theorem Exact.witness (d : h.Exact D Q) (hi : h.family.keep k i)
    (on : OnSupport t (h.support D Q).vertices M) : h.Witness i Q := by
  have c := d.crossing on hi
  obtain ⟨e,eq⟩ := Pf.crossing c
  obtain ⟨m,a⟩ := mem_filter.mp (show e ∈ M.filter (Cross (h.members i)) by simp [eq])
  obtain ⟨mx,b⟩ := Pf.extract on c m a
  rw [← h.zone_eq hi.1 d.1] at mx b
  exact ⟨hi,_,mx,d.level on hi m a,b⟩

namespace Witness

variable (w : h.Witness i Q)
include w

theorem paid : ∃ z M, OnSupport t ((h.zone i Q).erase z) M ∧ h.paid i Q M z := by
  obtain ⟨z,m,eq,M,p⟩ := w.term
  exact ⟨z,M,p,h.paid_of_term w.keep m p eq⟩

theorem descend (hj : h.family.keep k j) (sub : h.members j ⊆ h.members i) :
    h.Witness j Q := by
  obtain ⟨z,M,on,p⟩ := w.paid
  refine ⟨hj,?_⟩
  by_cases mz : z ∈ h.members j
  · have level := p.internal (h.pos hj) sub mz (h.split hj.1).1 (h.split_cross hj.1)
    rw [h.price_level,h.tip_height hj] at level
    have same (e) (m : e ∈ M) : e.1 ∈ h.members j ↔ e.2 ∈ h.members j := by
      by_contra no
      have hit : e ∈ M.filter (Cross (h.members j)) := mem_filter.mpr ⟨m,no⟩
      rw [p.closed (h.pos hj) sub mz] at hit
      exact notMem_empty _ hit
    have eq : h.members j ∩ (h.zone i Q).erase z = (h.zone j Q).erase z := by
      rw [← h.local_inter sub]
      ext y
      simp only [mem_inter,mem_erase]
      tauto
    have inside := Pf.covers_of_closed on same
    rw [eq] at inside
    have present := p.present
    rw [← h.zone_eq w.keep.1 (empty_subset _)] at present
    exact ⟨z,mem_inter.mpr ⟨mz,(mem_inter.mp present).2⟩,by exact_mod_cast level,inside⟩
  have c := p.crossings _ (h.pos hj) sub
  rw [UMP.Frozen.hit,ite_eq_right mz,add_zero] at c
  obtain ⟨e,eq⟩ := Pf.crossing c
  obtain ⟨m,a⟩ := mem_filter.mp (show e ∈ M.filter (Cross (h.members j)) by simp [eq])
  have level := (p.external (h.pos hj) sub m a (h.split hj.1).1 (h.split_cross hj.1)).2
  rw [h.price_level,h.tip_height hj] at level
  obtain ⟨mx,b⟩ := Pf.extract on c m a
  have eq' : h.members j ∩ (h.zone i Q).erase z = h.zone j Q := by
    rw [← h.local_inter sub]
    ext y
    have imp : y ∈ h.members j → y ≠ z := fun mem e => mz (e ▸ mem)
    simp only [mem_inter,mem_erase]
    tauto
  rw [eq'] at mx b
  exact ⟨_,mx,by exact_mod_cast level,b⟩

end Witness
end GMP.Panels.FrozenChart
