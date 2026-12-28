import GMP.Panels.BagBound
import GMP.Panels.Paired

/-!
# Histories of the short-range sweep

The geometric invariant is only required for reachable states.
It uses the actual sequence of days, including the consecutive
positions selected by the two central writes.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI GMP.Panels.Commit

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a}

inductive Reachable : h.Bag → Prop where
  | start : Reachable h.emptyBag
  | advance {B : h.Bag} {Z : Positions (Row n m)}
      (before : Reachable B) (bound : B.Bounded false)
      (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z) :
      Reachable (B.next Y)

end GMP.Panels.FrozenChart.Bag

