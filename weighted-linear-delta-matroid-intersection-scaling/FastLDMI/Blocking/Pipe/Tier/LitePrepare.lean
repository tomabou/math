import FastLDMI.Blocking.Pipe.Tier.LiteAssemblyTime

/-! Table installation and a descending slab list, determined before the first test. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

def installation (z : BandInput d V W D K) (y : Prepared d D K) :=
  Setup.compile (numericOrder d.capacity) (numericOrder_dense d.capacity) z.raw z.sources
    y.live y.color d.side d.levels (Fuel.store d.capacity) true

theorem installed (z : BandInput d V W D K) (y : Prepared d D K) :
    (installation z y).value =
      Setup.canonical (numericOrder d.capacity) z.raw z.sources y.live y.color d.side
        d.levels (Fuel.store d.capacity) true :=
  Setup.compile_value _

theorem installed_time (z : BandInput d V W D K) (y : Prepared d D K) :
    (installation z y).cost ≤
      (d.levels+1)*(800*memoryWidth d.capacity (Fuel.store d.capacity)) := by
  simpa only [Index,Fintype.card_fin] using
    (Setup.compile_cost (o:=numericOrder d.capacity) (A:=z.raw) (S:=z.sources)
      (L:=y.live) (φ:=y.color) (width:=d.side) (depth:=d.levels) (cap:=Fuel.store d.capacity)
      (mode:=true) (numericOrder_dense _))

def foundation (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) : Lite.Layout (Index d) (slotRoom h short) where
  area := ⟨z.sources,y.ordinary,d.side,d.levels⟩
  valid := ⟨by change Disjoint z.sources y.ordinary;rw [a.ordinary];exact disjoint_sdiff_self_right,
    Mosaic.side_pos h,capacity h⟩
  levels := rfl
  width := by change d.side+1 ≤ 2048*d.side;have := Mosaic.side_pos h;omega

theorem founded (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    (preparedZone z y).live = (foundation h short a).area.live := by
  change y.live = z.sources ∪ y.ordinary
  rw [a.ordinary,union_sdiff_self_eq_union,union_eq_right.mpr a.guide.subset]

def pilot (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) : Lite.Pilot (preparedZone z y) (slotRoom h short) (blocks y) :=
  Lite.assemble (w:=preparedZone z y) (rq:=slotRoom h short) (foundation h short a) (founded h short a) rfl

theorem offered (a : Ready z y) : y.labels.length ≤ d.capacity := by
  rw [a.labels,asks,List.length_map]
  exact a.room.small

theorem tiled (y : Prepared d D K) : (blocks y).length = d.levels :=
  Bank.rows_length ..

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

