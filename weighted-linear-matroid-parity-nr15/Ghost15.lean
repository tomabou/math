import NR15
import Lean.Meta.InferType
import Lean.PrivateName
import Lean.Util.FoldConsts

/-!
# Direct reference check for the two integer order witnesses

Run `lake env lean Ghost15.lean` after building NR15.

The check visits the declarations of *every imported NR15 module*, including
auxiliary declarations, private declarations, proofs and declarations outside
the path from the main theorem. It inspects occurrences of constant names in
types (T), values including opaque and theorem bodies (V), and right-hand
sides of recursor rules (R). The search tracks the following names.

* The entire `NR15.Tier.Study.Radix` namespace. Its mathematical definitions
  record the lexicographic order of labels and sums of pairs of labels.
* `NR15.Tier.Exterior.perturb` and its generated helpers. Ternary refinement
  gives the existential witness in `strict_refinement`. We also check the
  immediate users of that existence proof and of the refinement lemmas.

The mathematical integer functions are genuine Lean values, listed below.
They are not themselves proofs. The other entries must be proofs, predicates,
or the designated eliminators of the proposition `Study.Published`. For the
latter, every direct reference must be inside the type of a proof binder.
In particular, returning an arbitrary sort from such an eliminator does not
justify ignoring its value or its recursor rules.

The outer boundary in this version has the following roles.

* `weighted_lex` and `graded` relate actual graded labels to a greedy order.
  The proposition `Published` carries this fact in its `exact` field. Its
  constructor, flattened constructor, projection and three eliminators
  account for six other declarations. The final three have general motives.
* `publish` and `Top.all_rows` transfer the specification to actual rows.
  `Witness.Endpoint.extract` provides a price in an existential statement
  concerning the decoded list and its budget.
* `Builder.ticket_greedy` and `Exterior.Padding.first` use the existence
  theorem `Exterior.strict_refinement` to reason about the lifted labels.

This diagnostic is a check on named occurrences in imported Lean terms.
It is not a semantic information-flow or word-size theorem. It does not
exclude independent encodings under other names, inlining, or reasoning
that extracts data indirectly through a proposition. It does not inspect
unimported source files, native code or a particular machine.
-/
set_option autoImplicit false
namespace Ghost15
open Lean

def witnesses := #[
  `NR15.Tier.Study.Radix.radix, `NR15.Tier.Study.Radix.weight,
  `NR15.Tier.Study.Radix.prior, `NR15.Tier.Study.Radix.code,
  `NR15.Tier.Study.Radix.sumBits, `NR15.Tier.Study.Radix.bonus,
  `NR15.Tier.Study.Radix.factor, `NR15.Tier.Study.Radix.key,
  `NR15.Tier.Exterior.perturb
]

-- Lean's implementation of recursion on a list includes a matcher and
-- auxiliary definitions. In particular the generated `_unsafe_rec` helper is
-- present in the imported modules and must be included in the search.
def support := #[
  `NR15.Tier.Exterior.perturb._f,
  `NR15.Tier.Exterior.perturb._sunfold,
  `NR15.Tier.Exterior.perturb._unsafe_rec,
  `NR15.Tier.Exterior.perturb.match_1,
  `NR15.Tier.Exterior.perturb.match_1.splitter
]

def lemmas := #[
  `NR15.Tier.Exterior.perturb_add, `NR15.Tier.Exterior.perturb_order,
  `NR15.Tier.Exterior.perturb_ties, `NR15.Tier.Exterior.perturb_price,
  `NR15.Tier.Exterior.strict_refinement
]

def eliminators := #[
  `NR15.Tier.Study.Published.rec, `NR15.Tier.Study.Published.casesOn,
  `NR15.Tier.Study.Published.recOn
]

def watched (name : Name) : Bool :=
  let n := privateToUserName name
  (`NR15.Tier.Study.Radix).isPrefixOf n ||
  (`NR15.Tier.Exterior.perturb).isPrefixOf n ||
  lemmas.any (·.isPrefixOf n)

def mentions (s : NameHashSet) (e : Expr) : NameSet :=
  e.foldConsts {} fun n acc => if s.contains n then acc.insert n else acc

def refs (s : NameHashSet) (c : ConstantInfo) : NameSet × NameSet × NameSet := Id.run do
  let types := mentions s c.type
  let vals := ((c.value? (allowOpaque := true)).map (mentions s)).getD {}
  let mut rules : NameSet := {}
  if let .recInfo r := c then
    for rule in r.rules do rules := rules ++ mentions s rule.rhs
  return (types, vals, rules)

/-- Check the binding context of each occurrence, stopping only at the
domain of a lambda or Pi binder when that domain is itself a proposition.
An unrecognised term that still contains a tracked name fails the check. -/
def onlyProofBinders (s : NameHashSet) (owner : Name) : ℕ → Expr → MetaM Unit
  | 0, _ => throwError "binder check ran out of depth in {owner}"
  | fuel+1, e => do
    if (mentions s e).isEmpty then return
    match e with
    | .lam n t b bi | .forallE n t b bi =>
      unless ← Meta.isProp t do onlyProofBinders s owner fuel t
      Meta.withLocalDecl n bi t fun x =>
        onlyProofBinders s owner fuel (b.instantiate1 x)
    | .app f a =>
      onlyProofBinders s owner fuel f
      onlyProofBinders s owner fuel a
    | .mdata _ b => onlyProofBinders s owner fuel b
    | _ => throwError "unprotected occurrence in {owner}: {e}"

def predicate (c : ConstantInfo) : MetaM Bool :=
  Meta.forallTelescope c.type fun _ t => do return (← Meta.whnf t).isProp

def check (s : NameHashSet) (m : Name) (c : ConstantInfo) : MetaM String := do
  let n := privateToUserName c.name
  if witnesses.contains c.name then
    unless #[`NR15.Tier.StudyRadix,`NR15.Tier.StudyPrice,`NR15.Tier.Perturb].contains m do
      throwError "unexpected module for witness {c.name}"
    let expected := if c.name == `NR15.Tier.Study.Radix.sumBits then `Nat else `Int
    let numeric ← Meta.forallTelescope c.type fun _ t => do
      return (← Meta.whnf t).isConstOf expected
    unless numeric do throwError "expected result type {expected} for {c.name}"
    return "witness"
  if support.contains n then
    unless m == `NR15.Tier.Perturb do throwError "unexpected module for {c.name}"
    if c.isUnsafe then return "generated-unsafe"
    if c.isPartial then return "generated-partial"
    return "generated"
  if ← Meta.isProp c.type then return "proof"
  if ← predicate c then return "predicate"
  if eliminators.contains c.name then
    unless m == `NR15.Tier.StudyPublish do throwError "unexpected module for {c.name}"
    let verify := onlyProofBinders s c.name 256
    verify c.type
    if let some v := c.value? (allowOpaque := true) then verify v
    if let .recInfo r := c then
      for rule in r.rules do verify rule.rhs
    return "proof-binder"
  throwError "unexpected reference in a data declaration {m} / {c.name}: {c.type}"

def fmt (s : NameSet) : String :=
  String.intercalate "," (s.toArray.qsort Name.lt |>.toList.map toString)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut targets : NameHashSet := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`NR15).isPrefixOf m do continue
    for c in md.constants do
      if watched c.name then targets := targets.insert c.name
  for n in witnesses ++ lemmas do
    unless targets.contains n do throwError "missing target {n}"
  let some pub := env.checked.get.find? `NR15.Tier.Study.Published
    | throwError "missing Published"
  unless ← Elab.Command.liftTermElabM (predicate pub) do
    throwError "Published must be a proposition-valued specification"
  let mut mods := 0
  let mut count := 0
  let mut callers : NameSet := {}
  let mut seen : NameSet := {}
  let mut rows : Array String := #[]
  let mut proofs := 0
  let mut binders := 0
  let mut specs := 0
  let mut internal := 0
  let mut boundary := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`NR15).isPrefixOf m do continue
    mods := mods+1
    for c in md.constants do
      count := count+1
      let (a,b,d) := refs targets c
      if !targets.contains c.name && a.isEmpty && b.isEmpty && d.isEmpty then continue
      let tag ← Elab.Command.liftTermElabM (check targets m c)
      callers := callers.insert c.name
      seen := seen ++ a ++ b ++ d
      if tag == "proof" then proofs := proofs+1
      else if tag == "proof-binder" then binders := binders+1
      else if tag == "predicate" then specs := specs+1
      else internal := internal+1
      let side := if targets.contains c.name then "internal" else "boundary"
      if side == "boundary" then boundary := boundary+1
      rows := rows.push s!"{side}\t{tag}\t{m}\t{c.name}\tT={fmt a}\tV={fmt b}\tR={fmt d}"
  for n in witnesses ++ #[`NR15.Tier.Exterior.strict_refinement] do
    unless seen.contains n do throwError "no recorded references to {n}"
  for n in eliminators ++ #[`NR15.Tier.Exterior.Padding.first,`NR15.Tier.Builder.ticket_greedy] do
    unless callers.contains n do throwError "missing boundary declaration {n}"
  logInfo s!"Checked {count} declarations in {mods} imported NR15 modules"
  logInfo s!"Tracked {targets.size} names and classified {rows.size} declarations"
  logInfo s!"Outer boundary {boundary} declarations"
  logInfo s!"Internal values {internal}, proofs {proofs}, predicates {specs}, proof-binder only {binders}"
  for row in rows.qsort (· < ·) do logInfo row

end Ghost15
