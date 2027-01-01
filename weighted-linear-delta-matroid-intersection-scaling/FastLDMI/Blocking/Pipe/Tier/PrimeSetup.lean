import FastLDMI.Blocking.Pipe.Tier.PrimeFront

/-! The installer takes the actual row indices and copy codes returned by the table writers. The stage seeds then reuse these arrays. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

open Lite
set_option synthInstance.maxSize 2200

abbrev Loaded (d : Curve.Sizes) (K : Type) :=
  Setup.Kit (Index d) K (Fuel.store d.capacity)

def Face.fromRows (v : Face d D K) (ids : Index d → Label d) (copies : Label d → Label d) :
    Scalar.Zone (Index d) (Label d) K :=
  ⟨⟨numericOrder d.capacity,Bank.order _ _,∅,v.color,ids⟩,
    v.live,v.sources,∅,0,.resident,true,
    ⟨copies,Bank.numbers _ _⟩,Bank.stampAt _ _,serial_stable _ _,stamp_stable _ _⟩

open Setup in
def Face.load (v : Face d D K) : Result (Loaded d K) :=
  let n := Fintype.card (Index d)
  let cap := Fuel.store d.capacity
  let o := numericOrder d.capacity
  let y := Setup.labels n cap
  let r := Setup.rows o (numericOrder_dense d.capacity) cap
  let a := slotNames n cap
  let z := emptySet K o
  let x := invoke (blankRow K o.axis) ()
  let i := invoke (identityTable K (Bank.order n cap).axis) ()
  let t := invoke (omitCode K o.axis) (v.live,v.sources)
  let b := prepareBands K o t.value d.side d.levels
  let w := v.fromRows r.value (fun i => (y.value i).2.1)
  let s := seedLine w a.value v.live b.value
  ⟨⟨y.value,r.value,a.value,z.value,x.value,i.value,b.value,s.value⟩,
    bootOps+y.cost+r.cost+a.cost+z.cost+x.cost+i.cost+t.cost+b.cost+s.cost⟩

theorem Face.install_table (v : Face d D K) :
    let o := numericOrder d.capacity
    let cap := Fuel.store d.capacity
    let ids := Setup.rows o (numericOrder_dense d.capacity) cap
    let y := Setup.labels (Fintype.card (Index d)) cap
    v.fromRows ids.value (fun i => (y.value i).2.1) = v.boardZone := by
  simp only [Setup.rows_value _ (numericOrder_dense d.capacity) (Fuel.store d.capacity) v.color,
    Setup.labels_value]
  rfl

theorem Face.load_eq (v : Face d D K) : v.load = v.kit := by
  simp only [Face.load,v.install_table]
  rfl

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

