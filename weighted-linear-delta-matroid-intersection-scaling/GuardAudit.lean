import FastLDMI
import FastLDMI.CallAudit
import FastLDMI.Invocation
import Lean

/-! # Procedure guards in the elaborated time and correctness proof

This independent build check compares the direct dispatchers reachable
from `Executes` to the actual theorem bodies reachable from
`weighted_linear_delta_matroid_intersection`. The supplementary `Linked` proofs are checked
separately. Their mere existence cannot make a guard reachable.

The search covers project declarations. It is a syntactic dependency
check. The hypotheses on an individual call are established in its Lean
proof, not by graph traversal. See GuardAudit.md for scope.
-/

namespace GuardAudit
open FastLDMI

/- Compilation drops analysis parameters at the two Platter sites.
Check the equality on arbitrary arguments of the inner routines as well
as the occurrence of the top-level erasure identity in the main proof. -/

section
open LDMI Global Global.Finder
variable {V T I K : Type} [Field K]
  {b : ℕ} {ε C : ℝ}

theorem erased_issue (d : Platter.Plan ε V K) (m : V → V) (X : Arbor.Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) :
    Platter.Concrete.issue (Platter.Concrete.erase d) m X e idx h =
      Platter.issue d m X e idx h := rfl

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq K]
  {q : Compressed.Catalog}

theorem erased_query (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (u : Compressed.Uniform q C ε) (n : ℕ) (view : Platter.View (Axes T I) K)
    (live : Finset T) (g : ℕ) :
    Platter.Concrete.query tt ii ll (Platter.Concrete.functional u) n view live g =
      Platter.query tt ii ll u n view live g := rfl

end

open Lean

structure Entry where
  site : Name
  proofName : Name
  witness : Name
  rule : Name

def checks : Array Entry := #[
  ⟨``Cove.list, ``Cove.list_spec, ``Audit.Calls.cove_list, ``Pulse.call_run⟩,
  ⟨``Cove.leaf, ``Cove.leaf_spec, ``Audit.Calls.cove_leaf, ``Pulse.call_run⟩,
  ⟨``Reef.compile, ``Reef.compile_ok, ``Audit.Calls.reef_compile, ``Pulse.call_run⟩,
  ⟨``Reef.recover, ``Reef.Group.restore, ``Audit.Calls.reef_recover, ``Pulse.call_run⟩,
  ⟨``Dale.prepare, ``Dale.prepared, ``Audit.Calls.dale_prepare, ``Pulse.call_run⟩,
  ⟨``Dune.plant, ``Dune.plant_ok, ``Audit.Calls.dune_plant, ``Pulse.call_run⟩,
  ⟨``Brook.support, ``Brook.Built.pull, ``Audit.Calls.brook_support, ``Pulse.call_run⟩,
  ⟨``Brook.compute, ``Brook.provided, ``Audit.Calls.brook_compute, ``Pulse.call_under⟩,
  ⟨``TS2.Flat.init, ``TS2.Flat.init_ok, ``Audit.Calls.flat_init, ``Pulse.call_run⟩,
  ⟨``TS2.Flat.fetch, ``TS2.Flat.fetch_ok, ``Audit.Calls.flat_fetch, ``Pulse.call_run⟩,
  ⟨``TS2.Flat.eval, ``TS2.Flat.eval_eq, ``Audit.Calls.flat_eval, ``Pulse.call_run⟩,
  ⟨``TS2.Flat.pour, ``TS2.Flat.pour_ok, ``Audit.Calls.flat_pour, ``Pulse.call_run⟩,
  ⟨``TS2.Strip.solve, ``TS2.Strip.solve_ok, ``Audit.Calls.strip_solve, ``Pulse.call_run⟩,
  ⟨``TS2.Stitch.query, ``TS2.Stitch.query_ok, ``Audit.Calls.stitch_query, ``Pulse.call_under⟩,
  ⟨``Platter.issue, ``Platter.Piece.issued, ``Audit.Calls.issue_link, ``Pulse.call_under⟩,
  ⟨``Platter.query, ``Platter.assemble, ``Audit.Calls.query_link, ``Pulse.call_under⟩]

def expanded : Entry :=
  ⟨``Audit.DemandTrace.dispatch, ``Audit.DemandTrace.dispatch_paid,
    ``Audit.DemandTrace.dispatch_paid, ``Pulse.call_run⟩

def inner : Entry :=
  ⟨``Gate.View.Flow.send, ``Gate.View.Flow.send_paid,
    ``Gate.View.Flow.send_paid, ``Pulse.call_run⟩

def aliases : Array (Name × Name × Name × Name) := #[
  (``Platter.Concrete.issue, ``Platter.issue, ``erased_issue, ``Audit.Calls.issue_concrete),
  (``Platter.Concrete.query, ``Platter.query, ``erased_query, ``Audit.Calls.query_concrete)]

def localName (n : Name) : Bool :=
  [`FastLDMI,`LDMI,`_private.FastLDMI,`_private.LDMI].any (·.isPrefixOf n)

/-- Without theorem traversal, use the same operational edges as CostAudit.
With theorem traversal, follow values, including theorem proof terms.
In particular a theorem's declared type is not a proof edge. -/
def edges (proofs : Bool) : ConstantInfo → Array Name
  | .defnInfo c => c.value.getUsedConstants
  | .opaqueInfo c => c.value.getUsedConstants
  | .inductInfo c => if proofs then #[] else c.ctors.toArray
  | .ctorInfo c => if proofs then #[] else c.type.getUsedConstants
  | .thmInfo c => if proofs then c.value.getUsedConstants else #[]
  | _ => #[]

structure Reach where
  seen : NameSet := {}
  sites : NameSet := {}
  guards : NameSet := {}
  directProofs : NameSet := {}
  privateUsers : NameSet := {}
  deriving Inhabited

abbrev Walk := ReaderT Environment (StateM Reach)

partial def visit (proofs : Bool) (hidden : Name) (n : Name) : Walk Unit := do
  if !localName n || (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let some ci := (← read).find? n | return
  let ds := edges proofs ci
  if ds.contains ``Pulse.call then
    if ci matches .thmInfo _ then
      modify fun s => { s with directProofs := s.directProofs.insert n }
    else
      modify fun s => { s with sites := s.sites.insert n }
  if ds.contains ``Pulse.call_run || ds.contains ``Pulse.call_under then
    modify fun s => { s with guards := s.guards.insert n }
  if ds.contains hidden || ds.contains (hidden ++ `eq_1) then
    modify fun s => { s with privateUsers := s.privateUsers.insert n }
  for d in ds do visit proofs hidden d

def reach (env : Environment) (proofs : Bool) (hidden root : Name) : Reach :=
  ((visit proofs hidden root).run env).run {} |>.2

/-- Count both partial and saturated references, once per application
spine. Run only on the small caller definitions. -/
partial def arities (n : Name) (e : Expr) : List Nat :=
  match e with
  | .app .. =>
    let h := e.getAppFn.consumeMData
    let k := if h.isConstOf n then [e.getAppNumArgs] else arities n h
    k ++ e.getAppArgs.toList.flatMap (arities n)
  | .const m _ => if m == n then [0] else []
  | .letE _ t v b _ => arities n t ++ arities n v ++ arities n b
  | .lam _ t b _ | .forallE _ t b _ => arities n t ++ arities n b
  | .proj _ _ a | .mdata _ a => arities n a
  | _ => []

/-- Besides the two access rules, references inside reachable proofs
must belong to a registered proof, a generated auxiliary of such a proof,
an unfolding equation of a site or the simplifier's congruence law. -/
def knownProof (n : Name) : Bool :=
  [``Pulse.call_run,``Pulse.call_under,`FastLDMI.Pulse.call.congr_simp].contains n ||
  ((checks.push expanded).push inner).any (fun g =>
    g.proofName == n || g.site ++ `eq_1 == n ||
      (n.getPrefix == g.proofName && (match n with | .str _ s => s.startsWith "_proof_" | _ => false))) ||
  aliases.any (fun a => a.1 ++ `eq_1 == n)

open Elab Command

def verifySite (env : Environment) (ops : Reach) (site w : Name) : CommandElabM Unit := do
  unless ops.sites.contains site do throwError "Unreachable dispatcher {site}"
  let some (.defnInfo c) := env.find? site | throwError "Missing definition {site}"
  let some call := env.find? ``Pulse.call | throwError "Missing call"
  let ar := arities ``Pulse.call c.value
  unless ar == [call.type.getForallArity] do
    throwError "{site} should dispatch exactly once with all arguments, got {ar}"
  let some (.thmInfo t) := env.find? w | throwError "Missing witness {w}"
  let names := t.type.getUsedConstants
  unless names.contains site && names.contains ``Audit.Calls.Linked do
    throwError "Review the witness {w} for {site}"

def verifyGuard (env : Environment) (main : Reach) (s : Entry) : CommandElabM Unit := do
  let p := s.proofName
  unless main.guards.contains p do
    throwError "Proof {p} with guard missing from main proof dependencies"
  let some (.thmInfo t) := env.find? p | throwError "Expected theorem {p}"
  unless t.type.getUsedConstants.contains s.site do
    throwError "{p} does not mention {s.site} in its statement"
  let some rule := env.find? s.rule | throwError "Missing rule {s.rule}"
  unless (t.value.find? fun e => e.isAppOfArity s.rule rule.type.getForallArity).isSome do
    throwError "No fully applied {s.rule} in {p}"

/-- There is one extra proof about the minimum time of dispatch.
It can only project the cost in a proof of strict positivity. It does
not change the value or time of an operational call. -/
def inspectFloor (env : Environment) (hidden : Name) (ops fine main : Reach) :
    CommandElabM Unit := do
  let n := ``ServiceSteps.task_pos
  let some (.thmInfo d) := env.find? n | throwError "Missing minimum dispatch time"
  let some priv := env.find? hidden | throwError "Missing the private result"
  unless main.privateUsers.contains n && !ops.seen.contains n && !fine.seen.contains n do
    throwError "Review the scope of the positivity proof"
  unless d.type.getUsedConstants.contains ``Pulse.call &&
      !d.type.getUsedConstants.contains hidden &&
      arities hidden d.value == [priv.type.getForallArity] &&
      arities ``MM.Result.cost d.value == [2] do
    throwError "Review the single projection in the positivity proof"
  let some proj := d.value.find? (fun e => e.isAppOfArity ``MM.Result.cost 2 &&
    e.appArg!.isAppOfArity hidden priv.type.getForallArity) |
    throwError "The positivity proof should project the time directly"
  unless (d.value.find? (fun e => e.isAppOfArity ``Nat.add_pos_left 3 &&
      e.appArg! == proj)).isSome do
    throwError "The call duration should only be used as the right summand"
  let ok := [``Scaling.Task, ``Scaling.Task.Deterministic, ``Nat.add_pos_left, ``Nat.succ,
    ``OfNat.ofNat, ``Nat, ``instOfNatNat, ``Nat.succ_pos, ``MM.Result.cost, hidden]
  for k in d.value.getUsedConstants do
    unless ok.contains k do throwError "Unexpected reference to {k} in the positivity proof"

open FastLDMI.Invocation

def lifted : Name := `FastLDMI.Invocation.Lifted

def originalName (n : Name) : Option Name :=
  if n == ``Resolver.execute then some ``Pulse.call
  else if n == ``Resolver.agrees then some ``Pulse.call_run
  else if lifted.isPrefixOf n then some (n.replacePrefix lifted .anonymous)
  else none

/-- Decode the checked expressions independently of the emitter. An
occurrence of the new parameter may only occur in first argument position
at a dispatched constant. Every decoded expression has to match its
original, including the entire proof body for each theorem. -/
partial def retract (dispatch e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .app (.const n us) a => do
        guard (a == dispatch)
        return .const (← originalName n) us
    | .proj n i a => do
        return .proj (← originalName n) i (retract dispatch a)
    | _ => none

def checkExpression (n : Name) (isType : Bool) (before after : Expr) :
    CommandElabM Unit := do
  let x := mkFVar ⟨`checkingDispatch⟩
  unless (if isType then after.isForall else after.isLambda) &&
      after.bindingDomain!.isConstOf ``Resolver do
    throwError "Missing dispatch binder in {n}"
  let r := retract x (after.bindingBody!.instantiate1 x)
  unless !r.hasFVar && r.equal before do
    let part := if isType then "type" else "body"
    throwError "Decoding failed for the {part} of {n}"

def checkLift (env : Environment) (n : Name) : CommandElabM Unit := do
  let some root := originalName n | throwError "No original for {n}"
  let some a := env.find? root | throwError "Original {root} missing"
  let some b := env.find? n | throwError "Generalization {n} missing"
  unless a.levelParams == b.levelParams do throwError "Changed universes in {n}"
  checkExpression n true a.type b.type
  match a,b with
  | .defnInfo u, .defnInfo v => checkExpression n false u.value v.value
  | .thmInfo u, .thmInfo v => checkExpression n false u.value v.value
  | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => pure ()
  | _,_ => throwError "Unexpected or changed declaration kind in {n}"

def review (env : Environment) (hidden : Name) (ops : Reach) : CommandElabM Unit := do
  let installed := reach env false hidden ``Lifted.FastLDMI.Executes
  let allProofs := reach env true hidden ``Lifted.FastLDMI.integer_five_halves
  let other := reach env true hidden ``Lifted.FastLDMI.UniformCost.specialize
  let some exec := env.find? ``Resolver.execute | throwError "Missing return interface"
  let mut mapped : NameSet := {}
  let mut found : NameSet := {}
  for scope in [installed,allProofs,other] do
    for n in [hidden,``Pulse.call,``Pulse.call_run,``FastLDMI.Invocation.standard] do
      if scope.seen.contains n then throwError "Residual dependency on {n}"
    for n in scope.seen.toList do
      if lifted.isPrefixOf n && !mapped.contains n then
        checkLift env n
        mapped := mapped.insert n
  for n in installed.seen.toList do
    let some ci := env.find? n | continue
    if (edges false ci).contains ``Resolver.execute then
      found := found.insert n
      let some v := ci.value? | throwError "Missing invocation body {n}"
      unless arities ``Resolver.execute v == [exec.type.getForallArity] do
        throwError "Unexpected partial dispatch in {n}"
  for n in ops.sites.toList do
    unless found.contains (lifted ++ n) do throwError "Unmapped dispatch site {n}"
  unless found.toList.length == ops.sites.toList.length do
    throwError "New dispatch site after abstraction"
  unless allProofs.seen.contains ``Resolver.agrees && other.seen.contains ``Resolver.agrees do
    throwError "Return contract missing"
  logInfo m!"Recovered {mapped.toList.length} declarations with {found.toList.length} dispatch sites."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some call := env.find? ``Pulse.call | throwError "Missing call"
  let some hidden := (edges false call).find? (fun n =>
    privateToUserName? n == some `FastLDMI.Pulse.result)
    | throwError "Review procedure totalization"
  let ops := reach env false hidden ``FastLDMI.Executes
  let main := reach env true hidden ``FastLDMI.weighted_linear_delta_matroid_intersection
  let fine := reach env false hidden ``ServiceSteps.fee
  let replies := reach env false hidden ``Gate.Finishes
  for n in ops.sites.toList ++ main.sites.toList ++ fine.sites.toList ++ replies.sites.toList do
    unless ((checks.push expanded).push inner).any (·.site == n) || aliases.any (·.1 == n) do
      throwError "Unexamined dispatcher {n}"
  for n in main.directProofs.toList do
    unless knownProof n do
      throwError "Review the direct reference to Pulse.call in the proof of {n}"
  for n in main.guards.toList do
    unless n == ``Pulse.call_under || ((checks.push expanded).push inner).any (·.proofName == n) do
      throwError "Review the extra guard applied in {n}"
  inspectFloor env hidden ops fine main
  for n in ops.privateUsers.toList ++ main.privateUsers.toList ++ fine.privateUsers.toList ++ replies.privateUsers.toList do
    unless n == ``Pulse.call || n == ``Pulse.call_run || n == hidden ++ `eq_1 ||
        n == ``ServiceSteps.task_pos do
      throwError "Review the direct use of the private result in {n}"
  unless ops.privateUsers.contains ``Pulse.call && main.privateUsers.contains ``Pulse.call_run &&
      main.guards.contains ``Pulse.call_under do
    throwError "Review call, call_run and call_under"
  for s in checks do
    verifySite env ops s.site s.witness
    verifyGuard env main s
  verifySite env fine expanded.site expanded.witness
  verifyGuard env main expanded
  verifySite env main inner.site inner.witness
  verifyGuard env main inner
  unless main.seen.contains ``Audit.DemandTrace.protect && main.seen.contains ``Audit.DemandTrace.query_time do
    throwError "Missing transfer of the guard to the expanded search call"
  for n in [``Gate.termination,
            ``Gate.Route.forced,
            ``Gate.batches,
            ``Gate.Control.series,
            ``Gate.Paid.word,
            ``Gate.supplied,
            ``Gate.View.verified,
            ``Gate.Paid.form_word,
            ``Gate.prepared,
            ``Gate.Traces.call_list,
            ``Gate.Traces.trace,
            ``Gate.Built.iff,
            ``Gate.authentic,
            ``Gate.termination_flat,
            ``Gate.processed,
            ``Gate.fact,
            ``Gate.result,
            ``Gate.guaranteed,
            ``Gate.transfer,
            ``ChargePairs.align] do
    unless main.seen.contains n do throwError "Missing execution proof {n}"
  logInfo m!"The guarded procedure proof and the ordered replies are included in the main proof."
  for (n,original,lemmaName,w) in aliases do
    verifySite env ops n w
    let some bridge := env.find? lemmaName | throwError "Missing bridge {lemmaName}"
    let names := bridge.type.getUsedConstants
    unless names.contains n && names.contains original && checks.any (·.site == original) do
      throwError "Review the erasure equality for {n}"
  unless main.seen.contains ``Platter.Concrete.search_eq &&
      main.seen.contains ``Global.Concrete.root_eq do
    throwError "Root-search erasure missing from the main proof"
  let count := checks.size + aliases.size
  unless ops.sites.toList.length == count && main.guards.toList.length == checks.size + 3 do
    throwError "Review the site and guard counts"
  logInfo m!"{count} procedure sites, {checks.size} reachable guard proofs, {aliases.size} erased copies."
  logInfo m!"One additional dispatcher with an applied finite-execution guard in the expanded fees."
  logInfo m!"The view builder requires a finite child evaluation and returns an ordered trace."
  logInfo m!"Dependencies visited from Executes {ops.seen.toList.length}, from weighted_linear_delta_matroid_intersection {main.seen.toList.length}."

  review env hidden ops

end GuardAudit
