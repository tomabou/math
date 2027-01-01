import FastLDMI.Blocking.Pipe.Tier.LiteBoardBuild

/-! The only scalar inputs to the assembled front are the source set, public masks, labels, slot addresses and diagonal. In particular there is no raw-matrix operand or numerical buffer in these structures. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {u v : Answer d D K}
open Lite.Hardware

structure Face (d : Curve.Sizes) (D K : Type) where
  sources : SetOf d
  live : SetOf d
  ordinary : SetOf d
  color : Index d → Index d
  labels : List (Bid (Ticket D d.capacity) (Index d) K)
  diag : Index d → Index d → K
  split : Disjoint sources ordinary
  union : live = sources ∪ ordinary

def visible (a : Ready z y) : Face d D K :=
  ⟨z.sources,y.live,y.ordinary,y.color,y.labels,y.data.base,
    by rw [a.ordinary];exact disjoint_sdiff_self_right,
    by rw [a.ordinary,union_sdiff_self_eq_union,union_eq_right.mpr a.guide.subset]⟩

namespace Face

def boardZone (v : Face d D K) :=
  zone (numericOrder d.capacity) (fun _ _ => (0 : K)) v.sources v.live v.color
    (Fuel.store d.capacity) true

def kit (v : Face d D K) :=
  Setup.compile (numericOrder d.capacity) (numericOrder_dense d.capacity)
    (fun _ _ => (0 : K)) v.sources v.live v.color d.side d.levels
    (Fuel.store d.capacity) true

def rowLayout (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) : Lite.Layout (Index d) (slotRoom h short) where
  area := ⟨v.sources,v.ordinary,d.side,d.levels⟩
  valid := ⟨v.split,Mosaic.side_pos h,capacity h⟩
  levels := rfl
  width := by change d.side+1 ≤ 2048*d.side;have := Mosaic.side_pos h;omega

def pilot (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) :=
  Lite.assemble (w:=v.boardZone) (rq:=slotRoom h short) (v.rowLayout h short) v.union rfl

end Face

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

