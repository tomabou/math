import GMP.Panels.KeyLocal

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


theorem local_level (sol : B.Solves c₁ C) (mx : x ∈ h.zone J.val B.proposal)
    (hit : Harmonic.face t (B.interiorPart J C) x ≠ 0) :
    2*k+1 ≤ h.age c₁ + h.level x := by
  rw [B.zone_W] at mx
  obtain ⟨inH,mx⟩ := mem_inter.mp mx
  by_contra off
  have cut : Harmonic.face t (B.interiorPart J C) x = Harmonic.face t C x := by
    apply sum_congr rfl
    intro y _
    rw [interiorPart]
    split
    · rfl
    next no =>
      rw [mul_zero]
      by_contra e
      have z := right_ne_zero_of_mul (Ne.symm e)
      have away : y ∉ h.members J.val := by
        intro mem
        exact no ((B.zone_W J).symm ▸ mem_inter.mpr ⟨mem,sol.here y z⟩)
      have le := h.across_level (left_ne_zero_of_mul (Ne.symm e)) fun i hi hx => by
        rw [← h.common_top (h.peak J) hi inH hx]
        exact away
      have u := B.solution_level sol z
      omega
  rw [cut,sol.solves _ mx] at hit
  exact off (B.load_level hit)

theorem lower_defect (sol : B.Solves c₁ C) (busy : 0 < B.count (.inl J))
    (nz : B.defect J busy C x ≠ 0) : h.level x < h.age c₁ := by
  obtain ⟨y,my,hit,cover⟩ := Pf.remainder (history_core _ h.ok).bi (B.regular_pocket busy)
    (B.defect_here busy C) nz
  have lt := B.deleted_pocket busy (B.defect_here busy C _ nz) my cover
  have m := mem_of_mem_erase (mem_of_mem_erase my)
  rw [B.defect_image busy C m] at hit
  have le := B.local_level sol m hit
  omega


end Bag
end GMP.Panels.FrozenChart

