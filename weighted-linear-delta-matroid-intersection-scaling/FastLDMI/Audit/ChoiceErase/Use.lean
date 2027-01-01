import FastLDMI.Audit.ChoiceErase.Read

/-! # The actual installed slots of the sparse reader -/

namespace FastLDMI.Audit.ChoiceErase
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
  Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open Control
noncomputable section

section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)

/-- The same preparation as `seedFor`, including both set subtractions,
with arbitrary initial contents of every slot. -/
def initializeFrom (μ : List X) (old : X → Slot I X K) :=
  let L := invoke (omitCode K w.dia) (w.live,w.H)
  let T := invoke (omitCode K w.dia) (w.live,w.sources)
  let s := scatterFrom w old
  let t := Slot.asTape s.value μ
  let y := Slot.asCold s.value
  let d : Physical I X K := ((∅,.idle w.plan.base t),(y,[]))
  let o := (Slot.asBook s.value,y)
  let v : Seed I X K := ⟨L.value,T.value,d,o,Slot.asBill s.value⟩
  MM.Result.mk v (callWith 2+L.cost+callWith 2+T.cost+callWith 1+s.cost+
    fields 7+2*formNode 4+formNode 2+3*pair2+pair2+formNode 5+produce 1)

theorem initializeFrom_eq (μ : List X) (old : X → Slot I X K) :
    initializeFrom w μ old = seedFor w μ := by
  unfold initializeFrom
  rw [scatter_exact]
  rfl

theorem initializeFrom_paid (o : Function.Injective w.plan.ord)
    (q : Lite.Room w.plan.slot) (μ : List X) (old : X → Slot I X K) :
    ByLookup w q μ (initializeFrom w μ old).value ∧ (initializeFrom w μ old).cost ≤ 340*w.size := by
  rw [initializeFrom_eq,seedFor_value w o]
  exact ⟨byLookup o (Lite.Supplied.installed q μ),seedFor_cost w μ⟩
end

open Blocking.Tree BandInput BandInput.Swift
variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : BandInput.Prepared d D K}

/-- No inverse oracles are needed for the four message polls on any installed
slab of a legal trial. The actual setup cost includes all clearing/scatter
passes and the construction of the address arrays. -/
theorem paid_lookups (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    let r := installation z y
    let w := preparedZone z y
    let q := slotRoom h short
    r.cost ≤ (d.levels+1)*(800*memoryWidth d.capacity (Fuel.store d.capacity)) ∧
    ∀ v ∈ r.value.seeds, ∃ L H, ByLookup ((w.atLive L).slab H) q r.value.names v := by
  have o : Function.Injective (preparedZone z y).plan.ord := Bank.reverse.injective
  exact ⟨installed_time z y,fun _ e => all_lookups o (paid_start h short a).2.1 e⟩

end
end FastLDMI.Audit.ChoiceErase
