import GMP.Panels.SheetDisplay
import GMP.Panels.SheetContract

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

open UMP.Shell.Chain

namespace Sheet

variable {h} {I R I' R' : Type} [Fintype I] [Fintype I'] {p : h.Sheet I R} {q : h.Sheet I' R'}

variable [DecidableEq I] [Fintype R] [DecidableEq R]

namespace Regular

variable (reg : p.Regular h.plate)

open Matrix

theorem selection :
    h.plate.submatrix p.frame p.frame =
      (Shell.selected h.rootTable p.spent reg.display).submatrix reg.toFrame reg.toFrame := by
  ext i j
  rw [submatrix_apply,submatrix_apply,reg.correspond,h.swap_contact,reg.correspond,h.swap_contact]
  exact h.mask (cap p) _ _

include reg

theorem selected [Fintype (Shell.Frame p.height p.spent)] [DecidableEq (Shell.Frame p.height p.spent)] : (Shell.selected h.rootTable p.spent reg.display).det ≠ 0 := by
  rw [← det_submatrix_equiv_self reg.toFrame,← reg.selection]
  exact reg

open GMP.Certificate UMP.Dictionary
open scoped symmDiff

end Regular

end Sheet
end GMP.Panels.FrozenChart
