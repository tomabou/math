import FastLDMI.Main
import FastLDMI.ProjectionCosts
import FastLDMI.Pair24
import Lean

/-!
# Check matching projections in the run definitions

This is an independent *diagnostic*. It follows explicit data arguments
of five metered constructors, tracking projections and the corresponding
time projections in additive positions. Local names are distinguished by
binding site. An occurrence still unmatched when leaving a constructor
is passed to its enclosing constructor. Results carried unchanged, time
expressions alone, proof arguments, higher-order calls and the operations
inside array generators are outside this syntactic criterion. For the
latter cases see the associated proofs in FastLDMI.ProofChecks. No theorem
uses the outcome of this script. See Pairing.md and Pair24.md for scope and exceptions.

First validate the six previous roots without changing their tests. Then
extend the same traversal to twelve further roots and check the links to
the joint execution certificate, including its declared conclusions.
-/
namespace PairCheck24
open Lean

def localName (n : Name) : Bool :=
  [`FastLDMI,`LDMI,`_private.FastLDMI,`_private.LDMI].any (·.isPrefixOf n)

def nested (n : Name) (ci : ConstantInfo) : Array Name :=
  if !localName n then #[] else
  match ci with
  | .defnInfo c => c.value.getUsedConstants
  | .opaqueInfo c => c.value.getUsedConstants
  | .inductInfo c => c.ctors.toArray
  | .ctorInfo c => c.type.getUsedConstants
  | _ => #[]

def isPulseMk (n : Name) : Bool :=
  match n with
  | .str (.str (.str _ "FastLDMI") "Pulse") "mk" => true
  | _ => false

def isTickMk (n : Name) : Bool :=
  match n with
  | .str (.str (.str (.str _ "FastLDMI") "Spoke") "Tick") "mk" => true
  | _ => false

def isMeter (n : Name) : Bool :=
  n == `FastLDMI.MM.Result.mk || n == `FastLDMI.Arms.Dag.Measured.mk ||
    n == `FastLDMI.Numeric.Dispatch.Value.mk || isPulseMk n || isTickMk n

def valueName (n : Name) : Bool :=
  [`FastLDMI.Pulse.val,`FastLDMI.Spoke.Tick.val,`FastLDMI.MM.Result.value,
   `FastLDMI.Arms.Dag.Measured.result,`FastLDMI.Numeric.Dispatch.Value.out].contains n

def timeName (n : Name) : Bool :=
  [`FastLDMI.Pulse.time,`FastLDMI.Spoke.Tick.time,`FastLDMI.MM.Result.cost,
   `FastLDMI.Arms.Dag.Measured.time,`FastLDMI.Numeric.Dispatch.Value.ticks].contains n

structure Hit where
  form : Name
  origin : Name
  term : Expr
  deriving BEq, Inhabited

structure Uses where
  data : List Hit := []
  paid : List Hit := []
  pending : List (Nat × Hit) := []
  deriving Inhabited

def Uses.add (x y : Uses) : Uses :=
  ⟨(x.data ++ y.data).eraseDups,(x.paid ++ y.paid).eraseDups,(x.pending ++ y.pending).eraseDups⟩

structure Context where
  hits : Uses
  key : Hit
  deriving Inhabited

abbrev Scope := List Context

def owner (d : Scope) (e : Expr) : Hit := Id.run do
  let e := e.consumeMData
  if let .bvar i := e then
    if let some v := d[i]? then return v.key
  let n := e.getAppFn.constName?.getD `applied
  let t := e.instantiate (d.map (fun a => a.key.term)).toArray
  return ⟨`expression,n,t⟩

structure Report where
  serial : Nat := 0
  calls : Nat := 0
  resolved : Array Nat := #[]
  deferred : Array Nat := #[]
  seen : NameSet := {}
  rows : Array (Name × Hit × Bool) := #[]
  deriving Inhabited

abbrev M := ReaderT Environment (StateM Report)

def fresh (kind tag : Name) (u : Uses) : M Context := do
  let n := (← get).serial
  modify fun r => {r with serial := n + 1}
  return ⟨u,kind,tag,mkFVar ⟨Name.num kind n⟩⟩

def consider (site : Name) (data paid : Uses) : M Uses := do
  modify fun r => { r with calls := r.calls + 1 }
  let mut u := ([] : List (Nat × Hit))
  for (i,h) in (data.pending ++ paid.pending).eraseDups do
    if paid.paid.contains h then
      modify fun r => {r with resolved := r.resolved.push i}
    else u := (i,h) :: u
  for h in data.data do
    let idx := (← get).rows.size
    let found := paid.paid.contains h
    modify fun r => { r with rows := r.rows.push (site,h,found) }
    if !found then u := (idx,h) :: u
  return {pending := u}

partial def inspect (site : Name) (d : Scope) (e : Expr) : M Uses := do
  match e with
  | .bvar i => return (d[i]?.map Context.hits).getD {}
  | .mdata _ e => inspect site d e
  | .proj n i x =>
    let h ← inspect site d x
    if [`FastLDMI.Pulse,`FastLDMI.Spoke.Tick,`FastLDMI.MM.Result,
        `FastLDMI.Arms.Dag.Measured,`FastLDMI.Numeric.Dispatch.Value].contains n then
      if i == 0 then return {h with data := ([owner d x] ++ h.data).eraseDups, paid := []}
      return {h with paid := [owner d x]}
    return {h with paid := []}
  | .lam name _ b _ => inspect site ((← fresh `argument name {})::d) b
  | .letE name _ v b _ =>
    let u ← inspect site d v
    let c ← fresh `bound (v.consumeMData.getAppFn.constName?.getD name) u
    let w := match v.consumeMData with
      | .bvar i => d[i]?.getD c
      | _ => c
    inspect site (w::d) b
  | .app .. =>
    let f := e.getAppFn.consumeMData
    let a := e.getAppArgs
    let n := f.constName?.getD Name.anonymous
    if isMeter n && a.size == 3 then
      let x ← inspect site d a[1]!
      let y ← inspect site d a[2]!
      return ← consider site x y
    if (valueName n || timeName n) && a.size == 2 then
      let x := a[1]!
      let h ← inspect site d x
      if valueName n then return {h with data := ([owner d x] ++ h.data).eraseDups, paid := []}
      return {h with paid := [owner d x]}
    let mut h ← inspect site d f
    let mut t := ((← read).find? n).map ConstantInfo.type
    for x in a do
      let u ← inspect site d x
      let take := match t with
        | some (.forallE _ _ _ i) => i.isExplicit
        | _ => true
      if take then h := h.add u
      t := match t with
        | some (.forallE _ _ b _) => some b
        | _ => none
    if n == `HAdd.hAdd || n == `Nat.add then return h
    return {h with paid := []}
  | _ => return {}

/- Chase the run definitions, including generated helpers. -/
partial def visit (n : Name) : M Unit := do
  if !localName n || (← get).seen.contains n then return
  modify fun r => {r with seen := r.seen.insert n}
  let some ci := (← read).find? n | return
  let names := nested n ci
  if names.any isMeter then
    if let some e := ci.value? then
      let h ← inspect n [] e
      modify fun r => {r with deferred := r.deferred ++ (h.pending.map Prod.fst).toArray}
  for g in names do visit g

structure Link where
  site : Name
  form : Name
  origin : Name
  owner : Name
  lemmaName : Name

/-- Exceptions requiring a separate theorem in the verified library.
For the well-founded definition checked via its unary helper, we also
check the edge from the defining equation's head to its auxiliary. -/
def links : Array Link := #[
  ⟨`FastLDMI.Arms.TF.setup, `expression, `applied,
    ``FastLDMI.Arms.TF.setup, ``FastLDMI.Audit.Sites.setup_exact⟩,
  ⟨`FastLDMI.Arms.TJ.BuildMany.panel, `expression, `FastLDMI.Arms.TF.fill,
    ``FastLDMI.Arms.TJ.BuildMany.panel, ``FastLDMI.Audit.Sites.panel_exact⟩,
  ⟨`FastLDMI.Arms.TJ.Loom.openSet, `expression, `FastLDMI.Arms.TJ.Loom.allow,
    ``FastLDMI.Arms.TJ.Loom.openSet, ``FastLDMI.Audit.Sites.open_exact⟩,
  ⟨`FastLDMI.Arms.TJ.Seed.check, `expression, `applied,
    ``FastLDMI.Arms.TJ.Seed.check, ``FastLDMI.Audit.Scan.check_exact⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.probe, `expression, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Backend.seed,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.probe, ``FastLDMI.Pairing.trial_eq⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.runBurst._unary, `bound, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Chip.take,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.runBurst, ``FastLDMI.Pairing.raw_balance⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.wake, `bound, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Sensor.start,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.wake, ``FastLDMI.Pairing.open_eq⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.wake, `bound, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.start,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.wake, ``FastLDMI.Pairing.open_eq⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Registry.budget, `argument, `v,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Registry.budget, ``FastLDMI.Pairing.directory_paid⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Row.loadPages, `expression, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Page.load,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Row.loadPages, ``FastLDMI.Pairing.load_actual⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.conclude, `argument, `ρ,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.conclude, ``FastLDMI.Pairing.consume_eq⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.descend, `expression, `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.reduced,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.descend, ``FastLDMI.Pairing.pull_eq⟩,
  ⟨`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.descend, `bound, `r,
    ``FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire.descend, ``FastLDMI.Pairing.pull_eq⟩,
  ⟨`FastLDMI.Blocking.Tree.BandInput.Swift.physicalValue, `argument, `u,
    ``FastLDMI.Blocking.Tree.BandInput.Swift.physicalValue, ``FastLDMI.Pairing.publish_eq⟩,
  ⟨`FastLDMI.Blocking.Tree.BandInput.extract, `argument, `p,
    ``FastLDMI.Blocking.Tree.BandInput.extract, ``FastLDMI.Pairing.read_eq⟩,
  ⟨`FastLDMI.DTree.Registry.build, `expression, `applied,
    ``FastLDMI.DTree.Registry.build, ``FastLDMI.DTree.Registry.fresh_build⟩,
  ⟨`FastLDMI.MM.tabulate, `expression, `Vector.get,
    ``FastLDMI.MM.tabulate, ``FastLDMI.Audit.Tabulate.exact⟩,
  ⟨`FastLDMI.Pulse.mask, `expression, `applied,
    ``FastLDMI.Pulse.mask, ``FastLDMI.Audit.Cells.mask_exact⟩,
  ⟨`FastLDMI.Pulse.tab, `expression, `applied,
    ``FastLDMI.Pulse.tab, ``FastLDMI.Audit.Cells.tab_exact⟩]

/-- A local match is only recognized through sums, never just because a
time occurs in a condition or inside a product or a subtraction. -/
def linked (r : Report) (i : Nat) (ok : Bool) :=
  ok || (!r.deferred.contains i && r.resolved.contains i)

def count (r : Report) : Nat :=
  ((r.rows.mapIdx fun i (_,_,ok) => linked r i ok).filter id).size

namespace Samples
open FastLDMI.MM
def direct (x : Result Nat) : Result Nat := ⟨x.value, 3 + x.cost + 1⟩
def wrong (x y : Result Nat) : Result Nat := ⟨x.value, y.cost + 1⟩
def erased (x : Result Nat) : Result Nat := ⟨x.value, 0 * x.cost + 1⟩
def difference (x : Result Nat) : Result Nat := ⟨x.value, 4 - x.cost⟩
def shadow (x y : Result Nat) : Result Nat :=
  let v := x
  let w := v.value
  let v := y
  ⟨w, 4 + v.cost⟩
def outer (x : Result Nat) : Result (Result Nat) := ⟨⟨x.value,4⟩,x.cost + 1⟩
end Samples

def extra : Array Name := #[
  ``FastLDMI.Saved.Runs,
  ``FastLDMI.Saved.price,
  ``FastLDMI.Recording.Records,
  ``FastLDMI.Recording.Bill,
  ``FastLDMI.Movement.Runs,
  ``FastLDMI.Movement.time,
  ``FastLDMI.ServiceSteps.Emits,
  ``FastLDMI.ServiceSteps.bill,
  ``FastLDMI.ServiceSteps.method,
  ``FastLDMI.ServiceSteps.namedBill,
  ``FastLDMI.ServiceSteps.primitives,
  ``FastLDMI.ServiceSteps.invocations]

/-- Require proof-level provenance for the new executable roots. These are
direct references in the theorem statements or in the constructors of
the theorem's conclusions. No traversal through arbitrary proof bodies. -/
def certificate : Array Name := #[
  ``FastLDMI.ChargePairs.align,
  ``FastLDMI.ChargePairs.Same.mk,
  ``FastLDMI.ChargePairs.Exact.mk]

/-- For each newly reached constructor with a dependent projection: the
owner, a theorem explicitly about that owner, and projection origins
with multiplicity. Coverage of a projection by a theorem never replaces
the direct additive check below. -/
def extended : Array (Name × Name × List (Name × Name)) := #[
  (``FastLDMI.ClosedActions.batch, ``FastLDMI.ClosedActions.batch_eq,
   [(`bound, `FastLDMI.ClosedCapsule.direction),
    (`bound, `FastLDMI.ClosedCapsule.direction),
    (`bound, `FastLDMI.ClosedCapsule.shortRun)]),
  (``FastLDMI.ClosedActions.bill, ``FastLDMI.ClosedActions.bill_injective,
   [(`argument, `p)]),
  (``FastLDMI.ClosedActions.bySize, ``FastLDMI.ClosedActions.bySize_eq,
   [(`bound, `FastLDMI.ClosedActions.batch)]),
  (``FastLDMI.ClosedActions.chain, ``FastLDMI.ClosedActions.chain_eq,
   [(`argument, `p),
    (`bound, `y)]),
  (``FastLDMI.ClosedActions.enter, ``FastLDMI.ClosedActions.enter_eq,
   [(`argument, `p),
    (`bound, `a)]),
  (``FastLDMI.ClosedActions.execute, ``FastLDMI.ClosedActions.execute_eq,
   [(`bound, `FastLDMI.ClosedActions.applySegment),
    (`bound, `z)]),
  (``FastLDMI.ClosedActions.next, ``FastLDMI.ClosedActions.next_eq,
   [(`argument, `p),
    (`bound, `y)]),
  (``FastLDMI.ClosedActions.runs, ``FastLDMI.ClosedActions.runs_eq,
   [(`bound, `FastLDMI.ClosedActions.bySize),
    (`bound, `FastLDMI.ClosedActions.bySize),
    (`bound, `FastLDMI.ClosedActions.bySize),
    (`bound, `z)]),
  (``FastLDMI.ClosedActions.two, ``FastLDMI.ClosedActions.two_eq,
   [(`bound, `FastLDMI.ClosedActions.program),
    (`bound, `FastLDMI.ClosedActions.program),
    (`bound, `FastLDMI.Pulse.fst)]),
  (``FastLDMI.ClosedActions.update, ``FastLDMI.ClosedActions.update_eq,
   [(`bound, `FastLDMI.ClosedActions.applyPair),
    (`bound, `FastLDMI.ClosedActions.rotate)]),
  (``FastLDMI.ClosedCapsule.ask, ``FastLDMI.ClosedCapsule.ask_eq,
   [(`bound, `FastLDMI.ClosedCapsule.launch),
    (`bound, `FastLDMI.Gliding.Boxes.sector)]),
  (``FastLDMI.ClosedCapsule.attach, ``FastLDMI.ClosedCapsule.attach_eq,
   [(`bound, `FastLDMI.ClosedCapsule.weld),
    (`bound, `FastLDMI.Gliding.Cells.forest)]),
  (``FastLDMI.ClosedCapsule.bottom, ``FastLDMI.ChargePairs.base,
   [(`bound, `FastLDMI.ClosedCapsule.stop),
    (`bound, `FastLDMI.Gliding.Spool.Twin.start)]),
  (``FastLDMI.ClosedCapsule.castBlock, ``FastLDMI.ClosedCapsule.castBlock_eq,
   [(`bound, `FastLDMI.ClosedCapsule.compute),
    (`bound, `FastLDMI.DTree.Index.table)]),
  (``FastLDMI.ClosedCapsule.compute, ``FastLDMI.ClosedCapsule.compute_eq,
   [(`bound, `FastLDMI.ClosedCapsule.passMiddle),
    (`bound, `FastLDMI.ClosedCapsule.passSide),
    (`bound, `FastLDMI.ClosedCapsule.passSide)]),
  (``FastLDMI.ClosedCapsule.descend, ``FastLDMI.ChargePairs.descent,
   [(`bound, `FastLDMI.Gliding.Stride.fall),
    (`bound, `FastLDMI.Gliding.Stride.rejoin),
    (`bound, `z)]),
  (``FastLDMI.ClosedCapsule.direction, ``FastLDMI.ClosedCapsule.direction_eq,
   [(`bound, `FastLDMI.ClosedCapsule.build),
    (`bound, `FastLDMI.ClosedCapsule.dispatch),
    (`bound, `FastLDMI.Gliding.Layering.load)]),
  (``FastLDMI.ClosedCapsule.discharge, ``FastLDMI.ClosedCapsule.discharge_eq,
   [(`bound, `FastLDMI.Gliding.Queue.Tray.finish)]),
  (``FastLDMI.ClosedCapsule.dispatch, ``FastLDMI.ClosedCapsule.dispatch_eq,
   [(`bound, `FastLDMI.ClosedCapsule.stop),
    (`bound, `FastLDMI.Gliding.Layering.Tables.external)]),
  (``FastLDMI.ClosedCapsule.down, ``FastLDMI.ClosedCapsule.down_eq,
   [(`bound, `FastLDMI.ClosedCapsule.visit),
    (`bound, `t)]),
  (``FastLDMI.ClosedCapsule.fill, ``FastLDMI.ClosedCapsule.fill_eq,
   [(`bound, `FastLDMI.ClosedCapsule.castBlock),
    (`bound, `z)]),
  (``FastLDMI.ClosedCapsule.finish, ``FastLDMI.ClosedCapsule.finish_eq,
   [(`bound, `FastLDMI.ClosedCapsule.discharge),
    (`bound, `FastLDMI.Gliding.Carry.material)]),
  (``FastLDMI.ClosedCapsule.launch, ``FastLDMI.ClosedCapsule.launch_eq,
   [(`bound, `FastLDMI.ClosedCapsule.travel),
    (`bound, `FastLDMI.Gliding.Cells.install),
    (`bound, `FastLDMI.Gliding.Cells.vector),
    (`bound, `FastLDMI.Gliding.Cells.vector),
    (`bound, `FastLDMI.Gliding.Ship.tickets),
    (`bound, `FastLDMI.Gliding.Ship.warm),
    (`bound, `FastLDMI.Gliding.Stations.elements)]),
  (``FastLDMI.ClosedCapsule.layer, ``FastLDMI.ClosedCapsule.layer_eq,
   [(`bound, `FastLDMI.ClosedCapsule.walk),
    (`bound, `FastLDMI.Gliding.Layering.schedule),
    (`bound, `FastLDMI.Gliding.Layering.shift)]),
  (``FastLDMI.ClosedCapsule.long, ``FastLDMI.ClosedCapsule.long_eq,
   [(`bound, `FastLDMI.ClosedCapsule.direction),
    (`bound, `FastLDMI.ClosedCapsule.longRun),
    (`bound, `FastLDMI.ClosedCapsule.terminal)]),
  (``FastLDMI.ClosedCapsule.longRun, ``FastLDMI.ClosedCapsule.longRun_eq,
   [(`bound, `FastLDMI.ClosedCapsule.settle),
    (`bound, `FastLDMI.Gliding.Epoch.tripper),
    (`bound, `FastLDMI.Gliding.Reporter.number),
    (`bound, `FastLDMI.Gliding.Ride.boot)]),
  (``FastLDMI.ClosedCapsule.matrix, ``FastLDMI.ClosedCapsule.matrix_eq,
   [(`bound, `FastLDMI.ClosedCapsule.fill),
    (`bound, `FastLDMI.DTree.Index.axisCode),
    (`bound, `FastLDMI.Gliding.Boxes.number),
    (`bound, `FastLDMI.Gliding.Tiles.merge)]),
  (``FastLDMI.ClosedCapsule.onFin, ``FastLDMI.ClosedCapsule.onFin_eq,
   [(`bound, `FastLDMI.ClosedCapsule.book),
    (`bound, `FastLDMI.ClosedCapsule.down),
    (`bound, `FastLDMI.Global.Sweep.doubled)]),
  (``FastLDMI.ClosedCapsule.passMiddle, ``FastLDMI.ClosedCapsule.passMiddle_eq,
   [(`bound, `FastLDMI.ClosedCapsule.play),
    (`bound, `FastLDMI.Gliding.Carry.right)]),
  (``FastLDMI.ClosedCapsule.passSide, ``FastLDMI.ClosedCapsule.passSide_eq,
   [(`bound, `FastLDMI.ClosedCapsule.openAt),
    (`bound, `FastLDMI.ClosedCapsule.play)]),
  (``FastLDMI.ClosedCapsule.play, ``FastLDMI.ChargePairs.replay_tape,
   [(`bound, `FastLDMI.Gliding.Session.replay)]),
  (``FastLDMI.ClosedCapsule.quote, ``FastLDMI.ClosedCapsule.quote_eq,
   [(`bound, `FastLDMI.Gliding.Cells.tab)]),
  (``FastLDMI.ClosedCapsule.sample, ``FastLDMI.ClosedCapsule.sample_eq,
   [(`bound, `FastLDMI.ClosedCapsule.ask)]),
  (``FastLDMI.ClosedCapsule.settle, ``FastLDMI.ClosedCapsule.settle_eq,
   [(`bound, `FastLDMI.ClosedCapsule.finish),
    (`bound, `FastLDMI.Gliding.Layering.Tables.external)]),
  (``FastLDMI.ClosedCapsule.short, ``FastLDMI.ClosedCapsule.short_eq,
   [(`bound, `FastLDMI.ClosedCapsule.direction),
    (`bound, `FastLDMI.ClosedCapsule.shortRun),
    (`bound, `FastLDMI.ClosedCapsule.terminal)]),
  (``FastLDMI.ClosedCapsule.shortRun, ``FastLDMI.ClosedCapsule.shortRun_eq,
   [(`bound, `FastLDMI.ClosedCapsule.settle),
    (`bound, `FastLDMI.Gliding.Reporter.number),
    (`bound, `FastLDMI.Gliding.Ride.boot),
    (`bound, `FastLDMI.Gliding.Ride.drive)]),
  (``FastLDMI.ClosedCapsule.stop, ``FastLDMI.ClosedCapsule.stop_eq,
   [(`bound, `FastLDMI.ClosedCapsule.discharge),
    (`bound, `FastLDMI.ClosedCapsule.discharge)]),
  (``FastLDMI.ClosedCapsule.switch, ``FastLDMI.ChargePairs.turn,
   [(`bound, `FastLDMI.Gliding.Layering.shift),
    (`bound, `z)]),
  (``FastLDMI.ClosedCapsule.terminal, ``FastLDMI.ClosedCapsule.terminal_eq,
   [(`bound, `FastLDMI.ClosedCapsule.direction)]),
  (``FastLDMI.ClosedCapsule.travel, ``FastLDMI.ClosedCapsule.travel_eq,
   [(`bound, `FastLDMI.ClosedCapsule.select)]),
  (``FastLDMI.ClosedCapsule.visit, ``FastLDMI.ClosedCapsule.visit_eq,
   [(`bound, `FastLDMI.ClosedCapsule.attach)]),
  (``FastLDMI.ClosedCapsule.weld, ``FastLDMI.ClosedCapsule.weld_eq,
   [(`bound, `FastLDMI.ClosedCapsule.matrix),
    (`bound, `FastLDMI.Gliding.Tiles.overlay),
    (`bound, `FastLDMI.Gliding.Tiles.overlay),
    (`bound, `FastLDMI.Gliding.Tiles.overlay)]),
  (``FastLDMI.ClosedPricing.copy, ``FastLDMI.ClosedPricing.copy_eq,
   [(`bound, `FastLDMI.Pulse.fill),
    (`bound, `FastLDMI.Tier.Tiny.copyColumn),
    (`bound, `FastLDMI.Tier.Tiny.copyColumn),
    (`bound, `FastLDMI.Tier.Tiny.copyColumn)]),
  (``FastLDMI.ClosedPricing.fused, ``FastLDMI.ClosedPricing.fused_eq,
   [(`bound, `FastLDMI.ClosedActions.applyPair),
    (`bound, `FastLDMI.ClosedActions.rotate),
    (`bound, `FastLDMI.Pulse.fill)]),
  (``FastLDMI.ClosedPricing.initial, ``FastLDMI.ClosedPricing.initial_eq,
   [(`bound, `FastLDMI.Pulse.tab)]),
  (``FastLDMI.ClosedPricing.sweep, ``FastLDMI.ClosedPricing.sweep_eq,
   [(`bound, `FastLDMI.ClosedPricing.copy),
    (`bound, `FastLDMI.Pulse.walk)]),
  (``FastLDMI.Movement.choose, ``FastLDMI.Movement.choose_eq,
   [(`bound, `ite)]),
  (``FastLDMI.Movement.perform, ``FastLDMI.ChargePairs.movement,
   [(`bound, `FastLDMI.Global.Sweep.doubled)]),
  (``FastLDMI.ServiceSteps.pulseResult, ``FastLDMI.ChargePairs.kept,
   [(`argument, `v)]),
  (``FastLDMI.WindowSteps.Call.run, ``FastLDMI.ChargePairs.window,
   [(`bound, `FastLDMI.Gliding.Stations.elements),
    (`bound, `FastLDMI.Global.Sweep.doubled)])]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (sample,expect) in [(``Samples.direct,1),(``Samples.wrong,0),
      (``Samples.erased,0),(``Samples.difference,0),(``Samples.shadow,0),(``Samples.outer,1)] do
    let u := (((inspect sample [] ((env.find? sample).get!.value?.get!)).run env).run {}).2
    unless u.rows.size == 1 && count u == expect do
      throwError "Calibration failed on {sample} ({count u} / {u.rows.size})"

  let roots : M Unit := do
    visit `FastLDMI.Executes
    visit `FastLDMI.Evaluates
    visit `FastLDMI.Global.Program.Transcript.cost
    visit `FastLDMI.Operates
    visit `FastLDMI.operationCount
    visit `FastLDMI.Instructions
  let r := ((roots.run env).run {}).2
  let mut left := links
  let mut external := 0
  let mut direct := 0
  for (i,site,h,ok) in r.rows.mapIdx (fun i q => (i,q)) do
    if ok then direct := direct + 1
    if linked r i ok then continue
    unless r.deferred.contains i do
      throwError "Dropped a result at {site} ({h.form} {h.origin})"
    let some l := left.find? (fun l =>
        site == l.site && h.form == l.form && h.origin == l.origin) |
      throwError "Check the cost for {site} ({h.form} {h.origin})"
    let some (.thmInfo proof) := env.find? l.lemmaName | throwError "Missing theorem {l.lemmaName}"
    unless proof.type.getUsedConstants.contains l.owner do
      throwError "The statement of {l.lemmaName} does not mention {l.owner}"
    if l.owner != site then
      let some (.defnInfo d) := env.find? l.owner | throwError "Missing parent {l.owner}"
      unless d.value.getUsedConstants.contains site do
        throwError "Missing edge from {l.owner} to {site}"
    left := left.filter (fun g => site != g.site || h.form != g.form || h.origin != g.origin)
    external := external + 1
  for l in left do logError m!"Review stale entry {l.site}, {l.form}, {l.origin}"
  unless external == links.size && r.calls > 0 && direct > 0 do
    throwError "Incomplete pairing check"
  logInfo m!"Checked {r.calls} constructors and {r.rows.size} value projections in {r.seen.toList.length} declarations."
  logInfo m!"Additive charges in place {direct}, in an enclosing cost {count r - direct}, separate theorem links {external}."


  -- Begin with the checked prefix. Matching hypotheses are scoped to one
  -- declaration. The new rows have their own distinct binding identities.
  let more : M Unit := do
    for n in extra do visit n
  let u := ((more.run env).run r).2
  unless extra.size == 12 && extra.toList.eraseDups.length == extra.size do
    throwError "Expected twelve distinct additional roots"
  let mut refs : NameSet := {}
  for nm in certificate do
    let some ci := env.find? nm | throwError "Missing certificate {nm}"
    for ref in ci.type.getUsedConstants do refs := refs.insert ref
  for nm in extra do
    let some (.defnInfo _) := env.find? nm | throwError "Missing definition {nm}"
    unless u.seen.contains nm && refs.contains nm do
      throwError "Missing root or statement reference {nm}"
  let some (.thmInfo joint) := env.find? ``FastLDMI.ChargePairs.align |
    throwError "Missing joint theorem"
  unless joint.type.getUsedConstants.contains ``FastLDMI.ChargePairs.Same do
    throwError "Check the postcondition of the joint theorem"
  let some (.ctorInfo same) := env.find? ``FastLDMI.ChargePairs.Same.mk |
    throwError "Missing joint statement"
  for nm in [``FastLDMI.ChargePairs.Positions,``FastLDMI.ChargePairs.Exact] do
    unless same.type.getUsedConstants.contains nm do
      throwError "Check joint coverage of {nm}"
  let mut newDirect := 0
  let mut enclosing := 0
  for (i,site,h,ok) in u.rows.mapIdx (fun i q => (i,q)) do
    if i < r.rows.size then continue
    unless linked u i ok do
      throwError "Unaccounted projection at {site} ({h.form} {h.origin})"
    if ok then newDirect := newDirect + 1 else enclosing := enclosing + 1
  let mut covered : NameSet := {}
  let mut total := 0
  let rows := u.rows.extract r.rows.size u.rows.size
  for (site,proof,expected) in extended do
    if covered.contains site then throwError "Repeated extended site {site}"
    covered := covered.insert site
    let some (.thmInfo l) := env.find? proof | throwError "Missing theorem {proof}"
    unless l.type.getUsedConstants.contains site do
      throwError "The statement of {proof} does not mention {site}"
    let mut todo := expected
    for (s,h,ok) in rows do
      if s != site then continue
      unless ok && todo.contains (h.form,h.origin) do
        throwError "Changed projection at {site} ({h.form} {h.origin})"
      todo := todo.erase (h.form,h.origin)
      total := total + 1
    unless todo.isEmpty do throwError "Stale projection inventory at {site}: {todo}"
  unless total == rows.size && extended.size == 50 && total == 114 do
    throwError "Extended certificate incomplete: {total}/{rows.size} projections"
  logInfo m!"Reviewed {total} fresh direct projections against {extended.size} individual theorem statements."
  unless u.calls > r.calls && u.rows.size > r.rows.size &&
      newDirect + enclosing == u.rows.size - r.rows.size do
    throwError "Incomplete extended pairing check"
  logInfo m!"18 roots. Checked {u.calls} constructors and {u.rows.size} value projections in {u.seen.toList.length} declarations."
  logInfo m!"New projections charged in place {newDirect}, in an enclosing cost {enclosing}. All 12 additional names appear in the joint certificate."
end PairCheck24
