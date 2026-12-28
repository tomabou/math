import GMP.Panels.PfPiece

/-!
# Extracting the interior matching of one exposed cut
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

theorem covers_of_closed (h : OnSupport t U M) (same : ∀ e ∈ M, e.1 ∈ X ↔ e.2 ∈ X) :
    HasCover t.A (X ∩ U) := by
  refine ⟨_,h.restrict inter_subset_right ?_⟩
  intro f m
  rw [mem_inter,mem_inter,and_iff_left (h.2 _ m).2.1,and_iff_left (h.2 _ m).2.2,same _ m]

theorem extract (h : OnSupport t U M) (one : boundary X M = 1) (me : e ∈ M) (cr : Cross X e) :
    UMP.Frozen.exposed X e ∈ X ∩ U ∧ HasCover t.A ((X ∩ U).erase (UMP.Frozen.exposed X e)) := by
  have same (f) (m : f ∈ M.erase e) : f.1 ∈ X ↔ f.2 ∈ X := by
    by_contra no
    exact (mem_erase.mp m).1 (card_le_one.mp
      (show (M.filter (Cross X)).card ≤ 1 by unfold boundary at one; omega)
      f (mem_filter.mpr ⟨(mem_erase.mp m).2,no⟩) e (mem_filter.mpr ⟨me,cr⟩))
  have c := covers_of_closed (remove h me) same
  have eq : X ∩ ((U.erase e.1).erase e.2) = (X ∩ U).erase (UMP.Frozen.exposed X e) := by
    ext z
    simp only [mem_erase,mem_inter,UMP.Frozen.exposed]
    split
    · next l =>
      have ne : z ∈ X → z ≠ e.2 := fun m r => cr (iff_of_true l (r ▸ m))
      tauto
    · next no =>
      have ne : z ∈ X → z ≠ e.1 := fun m r => no (r ▸ m)
      tauto
  rw [eq] at c
  refine ⟨mem_inter.mpr ⟨exposed_mem cr,?_⟩,c⟩
  unfold UMP.Frozen.exposed
  split
  · exact (h.2 _ me).2.1
  · exact (h.2 _ me).2.2

end GMP.Panels.Pf
