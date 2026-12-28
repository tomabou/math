import GMP.Refresh.Bridge
import GMP.Panels.RimProbe

/-!
# The actual residual at the current completed tree

No regularity or matrix update is assumed by the caller. The
selection, the inverse and its compatible basis come from the
same committed sheet.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Refresh GMP.Search GMP.Search.Ordered.Input UMP.HI
open scoped Matrix

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} (B : h.Bag)
    {y x : h.Terminal}

theorem evaluated (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused y) (r : B.Unused x) (tie : h.age y + h.age x = 2*k+1) :
    B.table y x = B.lifted y ⬝ᵥ B.current *ᵥ B.lifted x + B.correction y x :=
  B.tree_residual (B.probe run l r tie)

end GMP.Panels.FrozenChart.Bag
