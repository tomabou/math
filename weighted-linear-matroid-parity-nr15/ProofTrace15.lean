import NR15
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-!
Check the dependency graph of the compiled NR15 theorem.

The traversal is restricted to NR15, NR53, UMP and OAI. Its edges include
references in declaration types, definition and proof bodies, and recursor
rules. Passing a checkpoint shows that the corresponding declaration is
reachable. It does not establish the necessity of a particular subproof.

After building NR15, run `lake env lean ProofTrace15.lean`.
Set `NR15_PATHS=1` to print shortest-path predecessor records. Each PATH
line contains the distance, declaration, predecessor and defining module.
The accompanying LOC lines give the name, declaration kind, first line,
selection line and last line. Zeroes mean no source range was recorded.
Set `NR15_INTEGERS=1` for direct references to the selected integer
primitives. Each EDGE line contains the primitive, caller and caller module.
Fields in all three records are separated by tabs.
-/
open Lean

namespace ProofTrace15

def root := `NR15.weighted_linear_matroid_parity

def bundled (m : Name) : Bool :=
  [`NR15, `NR53, `UMP, `OAI].any (·.isPrefixOf m)

def refs (c : ConstantInfo) : NameSet := Id.run do
  let mut used := c.getUsedConstantsAsSet
  if let .recInfo r := c then
    for rule in r.rules do
      used := used.insert rule.ctor
      for k in rule.rhs.getUsedConstants do used := used.insert k
  return used

def checkpoints := #[
  -- Published objective and indexed input
  `NR15.solved,
  `NR15.of_middle,
  `NR15.Spine.solve,
  `NR15.Goal,
  `NR15.Digit.Published.goal,
  `NR15.Digit.Solver.goal,
  `NR15.Digit.Solver.publish,
  `NR15.Digit.exponent_eq,
  `NR15.within_start,
  `NR15.Digit.publication_within,
  `NR53.Paired.data_matrix,
  `NR53.Paired.input_correct,
  `NR53.Paired.charged_arrange,
  `NR53.Paired.arranged_run,
  `NR53.Flow.materialize_run,
  `NR53.Flow.Returns,
  `NR53.Flow.Audited,
  `NR53.Flow.audit_run,
  `NR53.Flow.run,
  `NR53.Code.metered,
  `NR53.Free,
  -- Cost of the executed instructions
  `NR53.Flow.unique,
  `NR53.ReadRecipe.charged,
  `NR53.Chip.charge,
  `NR53.Code.run,
  `NR53.Paid.seq,
  `NR53.Paid.loop,
  `NR53.Paid.amortized,
  `NR53.Paced.seq,
  `NR53.Paced.choose,
  `NR53.Paced.amortized,
  -- Signed digits, reconstruction and operation counts
  `NR15.Digit.Solver.correct,
  `NR15.Digit.Solver.paid_digit,
  `NR15.Digit.Solver.paid_active,
  `NR15.Digit.Solver.first_digit,
  `NR15.Digit.Solver.one_digit,
  `NR15.Digit.prepare_count,
  `NR53.Phase.bound_count,
  -- Exponent descent
  `NR15.Boot.improve,
  `NR15.Boot.square,
  `NR15.Boot.base,
  `NR15.Cost.improve,
  `NR15.Mid.Solved.goal,
  `NR15.Mid.Solved.lift,
  `NR15.Mid.Solved.exit,
  `NR15.Cost.beta_recursive,
  `NR15.Cost.beta_upper,
  `NR15.Cost.rate_child,
  -- Upper band
  `NR15.Root.High.summit,
  `NR15.Root.High.enter,
  `NR15.Root.High.engine,
  `NR15.high_supply,
  `NR15.Flag.Aux.Epoch.program,
  `NR15.Bay.canPivot,
  `NR15.Root.TF.service,
  `NR15.Flag.Ordered.Bottom.Pass.Summit.terminal,
  `NR15.Root.High.Engine.exit,
  `NR15.Root.High.Engine.step_cost,
  `NR15.Root.High.Engine.run_paid,
  `NR15.Root.High.Chain.paid,
  `NR15.Root.High.Search.Graph.Fast.solve,
  `NR15.Root.High.Logbook.Volume.final_paid,
  `NR15.Root.High.Guard.System.paid,
  `NR15.Exception.paid,
  `NR15.Exception.Crew.pay_execute,
  `NR15.Hull.paid,
  `NR15.Spur.paid_engine,
  `NR15.Bridge.pivot,
  -- Weighted labels and the signed terminal subproblem
  `NR15.Tier.Market.Desk.correct,
  `NR15.Tier.Market.Desk.lift,
  `NR15.Tier.Market.Narrow.tariff,
  `NR15.Tier.Market.Narrow.pay,
  `NR15.Tier.SignedTerminal.Solver.cost,
  `NR15.Tier.Study.Record.solved,
  -- Middle band
  `NR15.Spine.middle_band,
  `NR15.Mid.assemble,
  `NR15.Mid.Engine.step_sum,
  `NR15.Route.constructed,
  `NR15.Route.stack_funded,
  `NR15.Route.paid_work,
  `NR15.Route.step_sound,
  `NR15.Route.paced_step,
  `NR15.Route.plan_accounted,
  `NR15.Route.plan_funded,
  `NR15.Route.paced_march,
  `NR15.Route.paced_finish,
  `NR15.Route.paced_start,
  `NR15.Route.paced_middle,
  `NR15.Route.paced_retryDay,
  `NR15.Route.paced_hit,
  `NR15.Anchor.retry,
  `NR15.Anchor.paced_reopen,
  `NR15.Anchor.paced_open,
  `NR15.Payments.Plan.Accounted.funded,
  `NR15.Payments.Plan.Checked.works,
  `NR15.Port.entries,
  `NR15.Port.landing,
  `NR15.Port.depart,
  `NR15.Root.Solo.Direct.descend,
  `NR15.Root.Solo.Direct.pay,
  `NR15.Root.Solo.Restore.pay_if,
  `NR15.Root.Solo.Restore.priced_run,
  -- Lower band
  `NR15.Digit.Late.Entry.available,
  `NR15.Digit.Late.Entry.arrival,
  `NR15.Digit.Late.paid_tail,
  `NR15.Digit.Close.Arrival.paid_record,
  `NR15.Digit.Close.Arrival.available,
  `NR15.Flag.Station.paid_advance,
  `NR15.Flag.Station.paid_close,
  `NR15.Flag.Station.paid_pivot,
  `NR15.Flag.Station.paid_finish_all,
  `NR15.Boundary.paid_next,
  `NR15.Digit.Sheets.paid_done,
  -- Charged algebra
  `NR53.square_product,
  `NR53.thin_product,
  `NR53.Elim.paid_eliminate,
  `NR53.Refine.paid,
  `NR53.Refine.bounded,
  `NR53.Postorder.Split.Pages.Compressed.paid_end,
  `NR53.SparseKeys.paid_step,
  `NR53.paid_truncated,
  `NR15.Rect.pay_multiply,
  `NR15.Rect.TensorRule.program,
  `NR15.Rect.scaled_cost,
  `NR53.Formula.square,
  `NR53.Formula.correct,
  `NR53.Flip.paid_thin,
  `OAI.LinearAlgebra.MatrixExponent.Integral.witness,
  `OAI.LinearAlgebra.MatrixExponent.Rectangle.benchmark,
  -- Unweighted augmentation and round accounting
  `NR53.Ordinary.HI.pass_ok,
  `NR53.Cursor.effort_bound,
  `UMP.HI.Carry.schedule_hit,
  `UMP.HI.Model.Span.rounds_sum,
  `UMP.HI.Model.Frame.Timed.bound,
  `UMP.Root.UnitStep.Stack.Model.correct,
  `UMP.Dictionary.Three.Batch.correct
]

-- These primitives and their fixed-cost wrappers are checked by name.
def arithmetic := #[
  `NR53.Code.times, `NR53.Code.quot, `NR53.Code.rem, `NR53.Code.scale,
  `NR53.Code.half, `NR53.Code.clip, `NR53.Code.halveLoop,
  `NR53.Fixed.times, `NR53.Fixed.quot, `NR53.Fixed.rem, `NR53.Fixed.scale,
  `NR53.Fixed.half, `NR53.Fixed.clip]

/-- Emit short groups of lines so that each message can be formatted independently. -/
def records (rows : Array String) : Elab.Command.CommandElabM Unit := do
  for i in [:((rows.size + 255) / 256)] do
    let group := rows.extract (256*i) (256*(i+1))
    logInfo (String.intercalate "\n" group.toList)

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let integers := (← IO.getEnv "NR15_INTEGERS") == some "1"
  let paths := (← IO.getEnv "NR15_PATHS") == some "1"
  let mut mods : Std.HashMap Name Name := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if #[`NR53.Main, `NR53.RefCode, `NR53.Worked].contains m then
      throwError "unexpected import of {m}"
    unless bundled m do continue
    for c in md.constants do
      if let some i := env.getModuleIdxFor? c.name then
        if env.header.moduleNames[i.toNat]! == m then mods := mods.insert c.name m
  unless mods.contains root do throwError "missing root theorem"
  let mut queue := #[root]
  let mut seen : Std.HashMap Name (Name × Nat) := {}
  seen := seen.insert root (root, 0)
  let mut edges : Std.HashSet String := {}
  for i in [:mods.size] do
    if i ≥ queue.size then break
    let n := queue[i]!
    let some c := env.checked.get.find? n | throwError "missing {n}"
    if c.isUnsafe || c.isPartial then
      throwError "reachable declaration excluded by Kernel.replay: {n}"
    let (_,depth) := seen[n]!
    for k in (refs c).toArray.qsort Name.lt do
      if arithmetic.contains k then
        edges := edges.insert s!"{k}\t{n}\t{mods[n]!}"
      if seen.contains k || !mods.contains k then continue
      seen := seen.insert k (n,depth+1)
      queue := queue.push k
  logInfo s!"Root {root}"
  logInfo "NR53.Main, NR53.RefCode and NR53.Worked absent from the imports"
  if seen.contains `NR53.weighted_linear_matroid_parity then
    throwError "unexpected dependency on the NR53 final theorem"
  logInfo "NR53.weighted_linear_matroid_parity is not reachable"
  for lib in #[`NR15, `NR53, `UMP, `OAI] do
    let total := queue.foldl (fun i k => if lib.isPrefixOf mods[k]! then i+1 else i) 0
    logInfo s!"{lib} reachable declarations {total}"
  for n in checkpoints do
    let some (_, d) := seen[n]? | throwError "not reached: {n}"
    logInfo s!"distance {d} | {n}"
  logInfo s!"Integer references {edges.size}"
  if integers then
    let rows := edges.toArray.qsort (· < ·)
    records (rows.map fun r => "EDGE\t" ++ r)
  if paths then
    let rows := queue.map fun n =>
      let (p,d) := seen[n]!
      s!"PATH\t{d}\t{n}\t{p}\t{mods[n]!}"
    records rows
    let mut locations := #[]
    for n in queue do
      let some c := env.checked.get.find? n | throwError "missing {n}"
      let loc ← findDeclarationRangesCore? n
      let (lo, pick, hi) := match loc with
        | some r => (r.range.pos.line, r.selectionRange.pos.line, r.range.endPos.line)
        | none => (0, 0, 0)
      locations := locations.push s!"LOC\t{n}\t{kind c}\t{lo}\t{pick}\t{hi}"
    records locations

end ProofTrace15
