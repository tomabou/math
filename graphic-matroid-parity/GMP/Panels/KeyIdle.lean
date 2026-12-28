import GMP.Panels.KeyLead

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


theorem idle_invisible (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (nz : C y ≠ 0) (idle : y ∈ h.idle B.proposal) : glyph (h.code y) = 0 := by
  by_contra vis
  obtain ⟨_,i,hi,no,eq⟩ := h.mem_idle.mp idle
  let P := fun b => b = h.bud i
  have e := B.expand run (B.chop_here P sol.here) (h.killed_chop P (B.killed sol)) vis
  unfold chop at e
  rw [ite_eq_left eq] at e
  apply nz
  rw [e]
  apply sum_eq_zero
  intro u _
  apply mul_eq_zero_of_left
  apply ite_eq_right
  intro all
  exact h.major_dummy (h.idle_dummy hi no B.sub (B.U_sub u.property) all) (B.U_major u.property)

theorem reachable (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (nz : C y ≠ 0) (hit : h.distant x y ≠ 0) : y ∈ h.activeSpace B.spent B.proposal := by
  refine mem_sdiff.mpr ⟨sol.here _ nz,?_⟩
  intro idle
  apply hit
  have no := B.idle_invisible run sol nz idle
  unfold distant
  split
  · next sep =>
    rw [h.spoke_sound sep,no]
    simp
  rfl


end Bag
end GMP.Panels.FrozenChart
