import GMP.Structures.View

/-!
# Certifying costed pseudocode

The tactic constructs a derivation in the small inductive language
GMP.Cost.Checked. It can use local hypotheses or supplied derivations for
subroutines. All output is rechecked by the Lean kernel.
-/

namespace GMP.CostProof

open Lean Meta Elab Tactic

private def indexRules : List (Name × Name) :=
  [(``Cost.add,``Cost.IndexOp.add), (``Cost.sub,``Cost.IndexOp.sub),
   (``Cost.mul,``Cost.IndexOp.mul), (``Cost.div,``Cost.IndexOp.div),
   (``Cost.mod,``Cost.IndexOp.mod), (``Cost.lt,``Cost.IndexOp.lt),
   (``Cost.le,``Cost.IndexOp.le), (``Cost.eq,``Cost.IndexOp.eq)]

private def fieldRules : List (Name × Name) :=
  [(``Cost.fadd,``Cost.FieldOp.add), (``Cost.fsub,``Cost.FieldOp.sub),
   (``Cost.fmul,``Cost.FieldOp.mul), (``Cost.fdiv,``Cost.FieldOp.div)]

private def proofName (whole : Bool) :=
  if whole then ``Cost.Checked else ``Cost.Expr

private def observe (a : Expr) (whole : Bool) : MetaM Expr :=
  if whole then mkAppM ``Cost.Checked.observe #[a] else pure a

private def closeWith (x : Expr) (f : Expr → MetaM Expr) (y : Expr) :
    MetaM Expr := do
  withLocalDeclD `x x fun t => f (mkApp y t)

private def lookup (F x y : Expr) (whole : Bool) (hs : Array Expr) :
    MetaM (Option Expr) := do
  unless y.isApp do return none
  for h in hs do
    let ty ← inferType h
    let chk := ty.isAppOf ``Cost.Checked
    if (chk && !whole) || (!chk && !ty.isAppOf ``Cost.Expr) then continue
    unless ← withReducible <| isDefEq ty.getAppArgs[0]! F do continue
    let p := ty.appArg!
    unless ← withReducible <| isDefEq p y.appFn! do continue
    let a := y.appArg!
    if a == x then return some (← observe h (whole && !chk))
    if chk then return some (← mkAppM ``Cost.Checked.input #[← move F x a,h])
    return some (← observe (← mkAppM ``Cost.Expr.input #[← view F x a,h]) whole)
  return none

/-- Keep the old argument and one computed scalar, pairing them
to expose the continuation to the same structural rules. -/
private def scalarBinder (x p k : Expr) (f : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let T ← prodTy (← inferType x) (← parts (← inferType p)).1
  withLocalDeclD `w T fun z => do
    let l ← mkAppM ``Prod.fst #[z]
    let r ← mkAppM ``Prod.snd #[z]
    f z (mkApp (k.replaceFVar x l) r)

partial def code (F : Expr) (hs : Array Expr) (whole : Bool) (x y : Expr) :
    MetaM Expr := do
  let y ← expose y
  if let some h ← lookup F x y whole hs then return h
  let decl := y.getAppFn.constName?.getD .anonymous
  if whole && decl == ``Cost.frame then
    let z := y.appArg!
    let (W,T) ← parts (← inferType z)
    let fn := y.appFn!.appArg!
    let h ← withLocalDeclD `s T fun t => code F hs true t (mkApp fn t)
    let h' ← mkAppOptM ``Cost.Checked.frame
      #[some F,none,none,some W,none,none,none,some h]
    if z == x then return h'
    return ← mkAppM ``Cost.Checked.input #[← move F x z,h']
  if decl == ``Cost.ret then
    let a := y.appArg!
    if whole then return ← mkAppM ``Cost.Checked.value #[← move F x a]
    return ← mkAppM ``Cost.Expr.value #[← scalar F (← inferType a), ← view F x a]
  if decl == ``Cost.bind then
    let p := y.appFn!.appArg!
    let k := y.appArg!
    if whole && !k.containsFVar x.fvarId! then
      let ha ← code F hs true x p
      let B := (← parts (← inferType p)).1
      let hb ← withLocalDeclD `z B fun z => code F hs true z (mkApp k z)
      return ← mkAppM ``Cost.Checked.pipe #[ha,hb]
    if let some ha ← observing? (code F hs false x p) then
      let hb ← scalarBinder x p k (code F hs whole)
      return ← mkAppM (if whole then ``Cost.Checked.bind else ``Cost.Expr.bind) #[ha,hb]
    if whole && p.isApp then
      let a := p.appArg!
      let T ← inferType a
      let sc ← scalar F T
      let z ← view F x a
      let ha ← withLocalDeclD `v T fun v => code F hs true v (mkApp p.appFn! v)
      let hb ← scalarBinder x p k (code F hs whole)
      return ← mkAppM ``Cost.Checked.invoke #[sc,z,ha,hb]
    throwError "The left side of the binder must be a scalar expression: {p}"
  if decl == ``Cost.branch then
    let t ← code F hs false x y.appFn!.appFn!.appArg!
    let a ← code F hs whole x (mkApp y.appFn!.appArg! (mkConst ``Unit.unit))
    let b ← code F hs whole x (mkApp y.appArg! (mkConst ``Unit.unit))
    return ← mkAppM (if whole then ``Cost.Checked.branch else ``Cost.Expr.branch) #[t,a,b]
  if decl == ``Cost.size || decl == ``Cost.neg || decl == ``Cost.isZero then
    let rule := if decl == ``Cost.size then ``Cost.Expr.size
      else if decl == ``Cost.neg then ``Cost.Expr.neg else ``Cost.Expr.isZero
    return ← observe (← mkAppM rule #[← view F x y.appArg!]) whole
  if decl == ``Cost.read then
    let h ← scalar F (← inferType y.appArg!)
    return ← observe (← mkAppM ``Cost.Expr.read #[h,← view F x y.appFn!.appFn!.appArg!,
      ← view F x y.appFn!.appArg!,← view F x y.appArg!]) whole
  if decl == ``Cost.conj || decl == ``Cost.disj then
    let rule := if decl == ``Cost.conj then ``Cost.Expr.conj else ``Cost.Expr.disj
    return ← observe (← mkAppM rule #[← view F x y.appFn!.appArg!,← view F x y.appArg!]) whole
  if let some n := indexRules.lookup decl then
    return ← observe (← mkAppM ``Cost.Expr.idx #[mkConst n,
      ← view F x y.appFn!.appArg!,← view F x y.appArg!]) whole
  if let some n := fieldRules.lookup decl then
    return ← observe (← mkAppM ``Cost.Expr.field #[← mkAppOptM n #[some F,none],
      ← view F x y.appFn!.appArg!,← view F x y.appArg!]) whole
  if whole && (decl == ``Cost.loop || decl == ``Cost.repeatUntil) then
    let op := if decl == ``Cost.loop then ``Cost.Checked.loop else ``Cost.Checked.repeatUntil
    let state := y.appArg!
    unless ← withReducible <| isDefEq x state do
      throwError "The initial state of the indexed loop must be the current tuple"
    let n ← view F x y.appFn!.appFn!.appArg!
    let b := y.appFn!.appArg!
    let T ← prodTy (mkConst ``Nat) (← inferType x)
    let body ← withLocalDeclD `w T fun w => do
      let i ← mkAppM ``Prod.fst #[w]
      let s ← mkAppM ``Prod.snd #[w]
      code F hs true w (mkApp2 b i s)
    return ← mkAppM op #[n,body]
  if whole && (decl == ``Cost.alloc || decl == ``Cost.extend) then
    let rule := if decl == ``Cost.alloc then ``Cost.Checked.alloc else ``Cost.Checked.extend
    let h ← scalar F (← inferType y.appArg!)
    return ← mkAppM rule #[h,← view F x y.appFn!.appArg!,← view F x y.appArg!]
  if whole && (decl == ``Cost.edit || decl == ``Cost.write) then
    let rule := if decl == ``Cost.edit then ``Cost.Checked.update else ``Cost.Checked.store
    let h ← scalar F (← inferType y.appArg!)
    return ← mkAppM rule #[h,← move F x y.appFn!.appFn!.appArg!,
      ← view F x y.appFn!.appArg!,← view F x y.appArg!]
  if whole && decl == ``Prod.mk && y.appArg!.isAppOf ``Prod.snd then
    let p := y.appArg!.appArg!
    let h ← code F hs true x p
    let val ← mkAppM ``Prod.fst #[p]
    let out := y.appFn!.appArg!
    let mv ← withLocalDeclD `z (← inferType val) fun z => do
      let reduced := out.replace fun e => if e == val then some z else none
      if reduced.containsFVar x.fvarId! then
        throwError "Output is not a projection of the returned tuple: {out}"
      move F z reduced
    return ← mkAppM ``Cost.Checked.output #[h,mv]
  if decl == ``Prod.mk then throwError "An explicit value/cost pair has no compilation rule"
  if let some b ← unfoldDefinition? y then return ← code F hs whole x b
  throwError "No {proofName whole} rule for {y}"

def certify (g : MVarId) (extra : Array Expr) : MetaM Unit := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let some F := goal.getAppArgs[0]? | throwError "Expected a cost model judgment"
  let mut hints := extra
  for l in (← getLCtx) do
    if l.isImplementationDetail then continue
    if l.type.isAppOf ``Cost.Checked || l.type.isAppOf ``Cost.Expr then
      hints := hints.push l.toExpr
  let h ← if goal.isAppOf ``Cost.Scalar then scalar F goal.appArg!
    else do
      let p := goal.appArg!
      let U ← whnf (← inferType p)
      withLocalDeclD `s U.bindingDomain! fun x => do
        let body := mkApp p x
        if goal.isAppOf ``Cost.View then return ← view F x body
        if goal.isAppOf ``Cost.Move then return ← move F x body
        if goal.isAppOf ``Cost.Checked || goal.isAppOf ``Cost.Expr then
          return ← code F hints (goal.isAppOf ``Cost.Checked) x body
        throwError "Expected a scalar program, expression, view or move"
  if !(← g.checkedAssign h) then
    throwError "The synthesized rule proves{indentExpr (← inferType h)}\ninstead of{indentExpr goal}"

elab "certify_cost" : tactic => liftMetaFinishingTactic fun g => certify g #[]

elab "certify_cost" " [" ts:term,* "]" : tactic => withMainContext do
  let hs ← ts.getElems.mapM fun t => do
    instantiateMVars (← elabTerm t none)
  liftMetaFinishingTactic fun g => certify g hs

end GMP.CostProof
