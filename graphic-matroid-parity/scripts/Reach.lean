import Lean

/-!
# Which declarations occur transitively in a proof term?

    lake env lean --run scripts/Reach.lean
    lake env lean --run scripts/Reach.lean --path GMP.main GMP.Capped.price_bound
    lake env lean --run scripts/Reach.lean --from GMP.main GMP.Batch.maximum
    lake env lean --run scripts/Reach.lean --path GMP.safeguarded GMP.Execution.Strict.paid

The default table follows the paper and docs/Referee.md. B counts edges
on a shortest path through stored values, including proof terms. D counts
edges on a shortest path when types or inductive metadata are also needed.
A dash means neither search found a path in the GMP and UMP modules.
Term syntax includes binder annotations and implicit arguments. The results
are for navigation. They do not establish proof necessity or runtime use.
-/

open Lean

namespace Reach

def roots : List Name :=
  [`GMP.main, `GMP.simplified, `GMP.safe_access, `GMP.adaptive, `GMP.sensitive,
   `GMP.safeguarded]

def inventory : List (String × List Name) :=
  [
    ("ump", [`UMP.project_comparison, `UMP.Augment.comparison_bound,
      `UMP.HI.Reverse.execute_frozen, `UMP.HI.Reverse.project_shortest,
      `UMP.Frozen.Chart.Admissible.balance]),
    ("setup", [`GMP.Panels.Shelf.Provides, `GMP.Search.Schedule.Plant.Working.correct,
      `GMP.Search.freeze, `GMP.Panels.Shelf.ready_table, `GMP.Panels.Shelf.solver_of_clients,
      `GMP.Panels.Shelf.Mode.Range, `GMP.Capped.limit, `GMP.combine, `GMP.uniform_solver,
      `GMP.Panels.Shelf.assemble, `GMP.Panels.Shelf.implementation]),
    ("1.1", [`GMP.MainStatement, `GMP.main]),
    ("2.1", [`GMP.Lower.deficit, `GMP.Tight.slack_identity, `GMP.Tight.append, `GMP.Tight.span]),
    ("3.1", [`GMP.Panels.FrozenChart.Exact.tight, `GMP.Panels.FrozenChart.Exact.crossing,
      `GMP.Panels.FrozenChart.Exact.level]),
    ("4.1", [`GMP.Panels.FrozenChart.Arm.unique, `GMP.Panels.FrozenChart.Arm.upper,
      `GMP.Panels.FrozenChart.ordinary_sealed, `GMP.Panels.FrozenChart.Scene.triangular,
      `GMP.Panels.Fragment.cut, `GMP.Panels.Fragment.earlier, `GMP.Panels.FrozenChart.Arm.only,
      `GMP.Panels.FrozenChart.Arm.hidden]),
    ("5.1", [`GMP.Panels.FrozenChart.two_units, `GMP.Panels.FrozenChart.fold,
      `GMP.Panels.FrozenChart.budget, `GMP.Panels.FrozenChart.bound_names]),
    ("5.2", [`GMP.Panels.FrozenChart.extension, `GMP.Panels.FrozenChart.support_allowed,
      `GMP.Panels.FrozenChart.Bag.permits_nested, `GMP.Panels.Permission.allowed]),
    ("6.1", [`GMP.Panels.Subdivision.Road.minor, `GMP.Panels.Commit.resolveStack_spec,
      `GMP.Panels.FrozenChart.Scene.day, `GMP.Panels.FrozenChart.Scene.Day.regular,
      `GMP.Panels.FrozenChart.Sheet.Regular.exchange]),
    ("7.1", [`GMP.Panels.Direction.spared, `GMP.Panels.Direction.live_before,
      `GMP.Panels.Board.Advance.progress, `GMP.Panels.Direction.possible_iff]),
    ("8.1", [`GMP.Panels.FrozenChart.Forecast.bound, `GMP.Panels.FrozenChart.Bag.restart]),
    ("9.1", [`GMP.Panels.FrozenChart.Bag.probe, `GMP.Panels.FrozenChart.Bag.tree_residual]),
    ("9.2", [`GMP.Panels.FrozenChart.Bag.Admitted.misses,
      `GMP.Panels.FrozenChart.Bag.Admitted.formula]),
    ("10.1", [`GMP.Panels.FrozenChart.two_more, `GMP.Panels.FrozenChart.local_bound]),
    ("10.2", [`GMP.Panels.FrozenChart.read_exists, `GMP.Panels.FrozenChart.read_equation,
      `GMP.Panels.FrozenChart.read_single]),
    ("10.3", [`GMP.Panels.FrozenChart.slot_allowance, `GMP.Panels.FrozenChart.TwoKeys.equation,
      `GMP.Panels.FrozenChart.Bag.Version.both]),
    ("11.1", [`GMP.Queries.Digit.Dynamic.Shape.lift, `GMP.Queries.Digit.Dynamic.Shape.query,
      `GMP.Queries.Net.move_spec, `GMP.Queries.Net.Valid.answer]),
    ("11.2", [`GMP.Press.two_name_program, `GMP.Third.three_name_program, `GMP.Capped.j3_square]),
    ("12.1", [`GMP.Capped.h1, `GMP.Records.directions, `GMP.Records.short_program]),
    ("12.2", [`GMP.Tour.Wiring.no_alternation, `GMP.Tour.Nested.card,
      `GMP.Queries.Anchor.Sized.linear]),
    ("12.3", [`GMP.Panels.FrozenChart.Bag.transfer, `GMP.Panels.FrozenChart.Bag.transfer_day,
      `GMP.Panels.FrozenChart.Bag.move_cut]),
    ("12.4", [`GMP.Four.Scene.Sound.resolve, `GMP.Four.Scene.Sound.correct,
      `GMP.Panels.FrozenChart.Bag.Evidence.transfer,
      `GMP.Panels.FrozenChart.Bag.Evidence.review, `GMP.Four.Scene.once]),
    ("13.1", [`GMP.Search.Amort.priced, `GMP.Search.U1.correct, `GMP.Search.Schedule.Correct]),
    ("13.2", [`GMP.Search.Motions.safe, `GMP.Search.Physical.merge_safe, `GMP.Search.Mini.edge,
      `GMP.Search.Wire.Site.old_blocked]),
    ("13.3", [`GMP.Search.Network.Low.for_turn, `GMP.Search.Network.High.first,
      `GMP.Search.Mirror.OK.firstSent]),
    ("13.4", [`GMP.Search.LocalGraph.Ledger.reservation_bound, `GMP.Search.Cert.issued_bound,
      `GMP.Search.LocalGraph.Ledger.inj]),
    ("14.1", [`GMP.Panels.Thick.near_device, `GMP.Sunrise.tiny_eq, `GMP.Sunrise.plain_program,
      `GMP.Sunrise.packed_program]),
    ("14.2", [`GMP.Panels.FrozenChart.direct_transfer, `GMP.Panels.FrozenChart.slab,
      `GMP.Panels.FrozenChart.invert, `GMP.Panels.Commit.trial_read]),
    ("14.3", [`GMP.Panels.FrozenChart.EntryList.joint, `GMP.Panels.FrozenChart.EntryList.covers,
      `GMP.Panels.FrozenChart.EntryList.agree]),
    ("15", [`GMP.Capped.Laws.tally, `GMP.Capped.price_bound, `GMP.Time.reduced_bound,
      `GMP.Reduction.ArrayCode.publicSolver_solves, `GMP.Capped.reduced_bound,
      `GMP.Capped.solves, `GMP.simplified_of_reduced, `GMP.simplified]),
    ("16", [`GMP.scalar_of_target, `GMP.Execution.Code.realize, `GMP.Execution.Code.scalar_spec,
      `GMP.Execution.Code.ordered, `GMP.Screen.execution, `GMP.screened, `GMP.Screen.Guaranteed,
      `GMP.Screen.exact_run, `GMP.Screen.solve, `GMP.main_iff, `GMP.Cost.Sparse.representable,
      `GMP.Execution.Code.executes_iff, `GMP.Execution.Code.explicit_spec,
      `GMP.Execution.Code.buildRows_exact, `GMP.guarded,
      `GMP.Execution.Table.implement_protected, `GMP.Screen.exact_price,
      `GMP.Execution.Constants.eliminate, `GMP.Execution.Constants.runs, `GMP.unit_literals,
      `GMP.safe_access, `GMP.Execution.Code.safe_result, `GMP.Execution.Code.safe_charge,
      `GMP.Screen.guarantee, `GMP.Instance.forest_iff_no_cycle,
      `GMP.Execution.Table.writeCells_realizes, `GMP.safe_access_of_units,
      `GMP.Execution.Physical.reserve_only, `GMP.Execution.Physical.read_only,
      `GMP.Execution.Physical.write_only, `GMP.Execution.Direct.routines]),
    ("extensions", [`GMP.Compact.exact_outer, `GMP.Compact.tight, `GMP.Compact.resume_trace,
      `GMP.compact, `GMP.Execution.Locality.pins_criterion, `GMP.Adaptive.complete,
      `GMP.Adaptive.compare_run, `GMP.Adaptive.Trace.execution_splice, `GMP.Adaptive.all_sizes,
      `GMP.adaptive, `GMP.Execution.Locality.profile, `GMP.sensitive, `GMP.Batch.maximum,
      `GMP.Shortcut.guarantee, `GMP.Shortcut.inspect_spec, `GMP.Shortcut.inspect_cost,
      `GMP.Shortcut.all_sizes, `GMP.Shortcut.small, `GMP.Execution.Locality.optimum_exec,
      `GMP.Execution.Locality.optimum_safe]),
    ("strict", [`GMP.Execution.Strict.reader_eq, `GMP.Execution.Strict.clean,
      `GMP.Execution.Strict.result, `GMP.Execution.Strict.reader_events,
      `GMP.Execution.Strict.measure, `GMP.Execution.Strict.clean_scan,
      `GMP.Execution.Strict.scan_price, `GMP.Execution.Strict.normalized,
      `GMP.Execution.Strict.seen, `GMP.Execution.Strict.paid,
      `GMP.Execution.Strict.contains_pass, `GMP.Execution.Strict.prior_length,
      `GMP.Execution.Strict.charge, `GMP.Execution.Strict.Outcome,
      `GMP.Execution.Strict.Statement, `GMP.Execution.Strict.Statement.safe,
      `GMP.Execution.Strict.solve, `GMP.safeguarded])
  ]

/-- Use the module recorded by Lean, including for private and generated names. -/
def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

def inScope (env : Environment) (n : Name) : Bool :=
  let m := origin env n
  (`GMP).isPrefixOf m || (`UMP).isPrefixOf m

/-- Unknown or external names must not turn into reports of absent paths. -/
def validate (env : Environment) (names : List Name) : IO Unit := do
  let bad := names.filter fun n => !inScope env n || !env.constants.contains n
  unless bad.isEmpty do
    throw <| IO.userError s!"Unknown or out-of-scope declarations: {bad}"

inductive Via where
  | body | statement | generated
  deriving BEq, Inhabited

def Via.label : Via → String
  | .body => "body"
  | .statement => "type"
  | .generated => "metadata"

abbrev Graph := Std.HashMap Name (Array (Name × Via))

/-- Follow the binding in the imported environment. A name in both a body
and its declaration type can be reached by a body edge. For non-valued
declarations retain Lean's standard inductive and recursor references. -/
def edges (env : Environment) (c : ConstantInfo) : Array (Name × Via) := Id.run do
  let types := c.type.getUsedConstantsAsSet
  let values := match c.value? (allowOpaque := true) with
    | some v => v.getUsedConstantsAsSet
    | none => ({} : NameSet)
  let all := if c.hasValue (allowOpaque := true) then types ++ values
             else c.getUsedConstantsAsSet
  let mut result := #[]
  for n in all do
    if inScope env n then
      let via := if values.contains n then Via.body
                 else if types.contains n then Via.statement else Via.generated
      result := result.push (n,via)
  return result

/-- Process each reachable declaration once, also for a multi-root table. -/
def graph (env : Environment) (starts : List Name) : IO Graph := do
  let mut g : Graph := {}
  let mut queue := starts.toArray
  let mut seen := NameSet.ofList starts
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some c := env.constants.find? n | throw <| IO.userError s!"Missing declaration {n}"
    let deps := edges env c
    g := g.insert n deps
    for (m,_) in deps do
      unless seen.contains m do
        seen := seen.insert m
        queue := queue.push m
  return g

structure Step where
  prev : Name
  via : Via
  depth : Nat
  deriving Inhabited

abbrev Tree := Std.HashMap Name Step

/-- Breadth-first search in one of the two graphs. -/
def search (g : Graph) (start : Name) (bodyOnly : Bool) : IO Tree := do
  let mut visited : Tree := {}
  visited := visited.insert start ⟨start,.body,0⟩
  let mut queue := #[start]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let depth := visited[n]!.depth + 1
    for (m,via) in g[n]! do
      if bodyOnly && via != .body then continue
      unless visited.contains m do
        visited := visited.insert m ⟨n,via,depth⟩
        queue := queue.push m
  return visited

def cell (body full : Tree) (n : Name) : String :=
  match body[n]?, full[n]? with
  | some step, _ => s!"B{step.depth}"
  | none, some step => s!"D{step.depth}"
  | _, _ => "-"

def matrix (env : Environment) (starts : List Name) (groups : List (String × List Name)) :
    IO Unit := do
  let names := groups.flatMap Prod.snd
  validate env (starts ++ names)
  let g ← graph env starts
  let mut columns := #[]
  for root in starts do
    let body ← search g root true
    let full ← search g root false
    columns := columns.push (names.map (cell body full) |>.toArray)
  IO.println <| String.intercalate "\t" (["section","declaration","module"] ++ starts.map toString)
  let mut i := 0
  for (sectionName,targets) in groups do
    for n in targets do
      let cells := columns.toList.map fun col => col[i]!
      IO.println <| String.intercalate "\t" ([sectionName,toString n,toString (origin env n)] ++ cells)
      i := i + 1

def path (env : Environment) (start target : Name) : IO Unit := do
  validate env [start,target]
  let g ← graph env [start]
  let body ← search g start true
  let tree ← if body.contains target then pure body else search g start false
  unless tree.contains target do
    IO.println s!"No path in GMP and UMP from {start} to {target}."
    return
  let mut chain := [target]
  let mut n := target
  while n != start do
    n := tree[n]!.prev
    chain := n :: chain
  IO.println "depth\tincoming\tdeclaration\tmodule"
  for m in chain do
    let step := tree[m]!
    let label := if m == start then "root" else step.via.label
    IO.println s!"{step.depth}\t{label}\t{m}\t{origin env m}"

end Reach

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `GMP}] {}
  match args with
  | [] => Reach.matrix env Reach.roots Reach.inventory
  | ["--path",start,target] => Reach.path env start.toName target.toName
  | "--from" :: start :: first :: rest =>
    Reach.matrix env [start.toName] [("query",(first :: rest).map String.toName)]
  | _ => throw <| IO.userError "Usage: Reach.lean [--path ROOT TARGET | --from ROOT TARGET...]"
