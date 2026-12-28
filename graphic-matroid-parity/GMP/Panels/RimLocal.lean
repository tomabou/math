import GMP.Panels.RimTest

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

variable {v w : B.Rim}


theorem region_together (mx : x ∈ B.region v) (my : y ∈ B.region v) :
    t.block x = t.block y := by
  rcases v with u|⟨J|p,l⟩|z
  · exact congrArg _ ((mem_singleton.mp mx).trans (mem_singleton.mp my).symm)
  · have L := ((h.mem_top (h.peak J)).mp (mem_inter.mp mx).1).1
    have R := ((h.mem_top (h.peak J)).mp (mem_inter.mp my).1).1
    exact L.trans R.symm
  · exact congrArg _ ((mem_singleton.mp mx).trans (mem_singleton.mp my).symm)
  · exact congrArg _ ((mem_singleton.mp mx).trans (mem_singleton.mp my).symm)

theorem region_sep (mx : x ∈ B.region v) (my : y ∈ B.W) (out : y ∉ B.region v)
    (i : ℕ) (hi : h.Outer i) (hx : x ∈ h.members i) : y ∉ h.members i := by
  obtain ⟨J,g,rfl,rfl⟩ := h.scope_belongs mx hi hx
  intro m
  apply out
  change y ∈ h.zone J.val B.proposal
  rw [B.zone_W]
  exact mem_inter.mpr ⟨m,my⟩

theorem internally_null (my : y ∈ B.region v) : Harmonic.face t (B.testRow v) y = 0 := by
  have one (x : Node n m) (eq : y = x) : Harmonic.face t (atom x) y = 0 := by
    subst y
    have diag : Pf.contact t x x = 0 := Harmonic.null (history_core _ h.ok).bi _
    simp [Harmonic.face,atom,diag]
  rcases v with u|⟨J|p,l⟩|z
  · exact one _ (mem_singleton.mp my)
  · exact h.null y my
  · exact one _ (mem_singleton.mp my)
  · exact one _ (mem_singleton.mp my)

theorem internally_quiet (my : y ∈ B.region v) : h.audible (B.endpoint v) y = 0 := by
  unfold audible
  rw [B.endpoint_signal]
  apply sum_eq_zero
  intro x _
  by_cases nz : B.portRow v x = 0
  · exact mul_eq_zero_of_left nz _
  rw [distant,ite_eq_right (not_ne_iff.mpr (B.region_together (h.row_support nz) my)),mul_zero]


end Bag
end GMP.Panels.FrozenChart

