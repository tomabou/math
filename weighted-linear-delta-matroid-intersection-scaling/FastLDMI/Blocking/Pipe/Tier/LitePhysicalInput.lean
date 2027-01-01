import FastLDMI.Blocking.Pipe.Tier.LiteSessionNumeric

/-! The input already contains each diagonal tile at height zero. The remaining matrix entries are available solely via paid service callbacks. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

theorem diag_exact (a : Ready z y) (H : SetOf d) (s : H ∈ blocks y) :
    block H y.data.base = block H z.raw := by
  funext i j
  simp only [block]
  split
  next h =>
    obtain ⟨x,v,e⟩ := Scalar.band_rows s h.2 h.1
    have t := a.diagonal.2 i v j x e
    have b : y.data.terms i = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (a.diagonal.1 i v))
    simpa only [b,List.map_nil,List.sum_nil,add_zero] using t
  rfl

theorem installed_ready (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    Lite.Hardware.Suitable y.data.base (installation z y).value.names (pilot h short a) := by
  refine ⟨Lite.Hardware.common_pilot (w:=preparedZone z y)
      (rq:=slotRoom h short) (foundation h short a) (founded h short a) rfl,
    diag_exact a,Bank.reverse,?_⟩
  have k := capacity h
  have u := Bank.program_valid (o:=numericOrder d.capacity) (cap:=Fuel.store d.capacity)
    a.guide a.hue k
  rw [installed]
  unfold preparedZone blocks
  rw [a.ordinary,a.colors]
  exact ⟨_,_,u⟩

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

