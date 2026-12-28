import GMP.Panels.CodeInside
import GMP.Panels.Ancestry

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


open Ancestry GMP.Search.Cuts.Family

abbrev CutId (i : ℕ) := h.family.cid k i

def charts (_h : FrozenChart G s t k a) := (Ancestry.setup (GMP.Tree.capacity n m,a.cuts)).1.2

theorem charts_ready : Ancestry.Prepared h.fits h.charts :=
  (Ancestry.setup_spec h.fits).2.1

theorem cut_lt (hi : h.family.keep k i) :
    h.CutId i < 2*GMP.Tree.capacity n m := cid_bound h.frame.book.bound hi.1

theorem cut_edge (hi : h.family.keep k i) :
    h.fits.tree.Child (h.family.cursor k (.wall i)).1 (h.CutId i) := by
  have pos := cid_pos h.family k i
  have e := h.fits.tree.edge pos (h.fits.cut_valid (h.cut_lt hi))
  have eq : h.fits.tree.parent (h.CutId i) = (h.family.cursor k (.wall i)).1 := by
    change Ancestry.parent (GMP.Tree.capacity n m,a.cuts) (h.CutId i) = _
    rw [Ancestry.parent,ite_eq_left (h.cut_lt hi)]
    change (Frozen.getRow a.cuts (h.CutId i)).parent = _
    rw [Ancestry.Row.parent,h.recorded.active _ hi]
    rfl
  exact eq ▸ e

theorem name_edge (x : Node n m) :
    h.fits.tree.Child (h.family.cursor k (.raw x)).1 (2*GMP.Tree.capacity n m+num x) := by
  have e := h.fits.raw_edge (x := num x) (GMP.Search.Names.bound x)
  change h.fits.tree.Child (Frozen.getRow a.cuts (num x)).smallest _ at e
  rw [h.recorded.raw] at e
  exact e

end GMP.Panels.FrozenChart
