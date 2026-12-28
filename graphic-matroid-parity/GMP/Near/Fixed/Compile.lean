import GMP.Near.Fixed.Formula

/-!
# Elaborating fixed formulas into checked expressions

The tactic follows scalar arithmetic, indexed reads and ordinary
conditionals. It emits applications of Formula combinators only.
Lean checks the resulting program against the pure function supplied
in the goal. No equality of whole arrays is compiled.
-/

namespace GMP.Near.Fixed.Compile

open Lean Meta Elab Tactic GMP.CostProof

private def ops : List (Name × Name) :=
  [(``HAdd.hAdd,``Formula.add),(``HSub.hSub,``Formula.sub),(``HMul.hMul,``Formula.mul),
   (``HDiv.hDiv,``Formula.div),(``HMod.hMod,``Formula.mod),(``Nat.add,``Formula.add),
   (``Nat.sub,``Formula.sub),(``Nat.mul,``Formula.mul),(``Nat.div,``Formula.div),
   (``Nat.mod,``Formula.mod),(``Bool.and,``Formula.and),(``Bool.or,``Formula.or)]

private def comps : List (Name × Name) :=
  [(``Eq,``Formula.eq),(``LE.le,``Formula.le),(``LT.lt,``Formula.lt),
   (``Nat.le,``Formula.le),(``Nat.lt,``Formula.lt)]

private def isProj (e : Expr) := e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd

private partial def projection (x y : Expr) : Bool :=
  y == x || (isProj y && projection x y.appArg!)

private def fixed (F x y : Expr) : MetaM Expr := do
  mkAppM ``Formula.pure #[← scalar F (← inferType y),← view F x y]

private def select (F x a i d : Expr) (compile : Expr → MetaM Expr) : MetaM Expr := do
  mkAppM ``Formula.read #[← scalar F (← inferType d),← view F x a,← compile i,← view F x d]

private partial def code (F : Expr) (hs : Array Expr) (x y : Expr) : MetaM Expr := do
  let y := y.consumeMData.headBeta
  if !y.containsFVar x.fvarId! || projection x y then return ← fixed F x y
  if let .letE _ ty val body _ := y then
    if (← observing? (scalar F ty)).isSome then
      let p ← code F hs x val
      let T ← prodTy (← inferType x) ty
      return ← withLocalDeclD `w T fun z => do
        let l ← mkAppM ``Prod.fst #[z]
        let r ← mkAppM ``Prod.snd #[z]
        let q ← code F hs z ((body.instantiate1 r).replaceFVar x l)
        mkAppM ``Formula.save #[p,q]
    return ← code F hs x (body.instantiate1 val)
  if y.isApp then
    for h in hs do
      let t ← inferType h
      unless t.isAppOf ``Formula do continue
      unless ← withReducible <| isDefEq t.getAppArgs[0]! F do continue
      unless ← withReducible <| isDefEq t.appArg! y.appFn! do continue
      let arg := y.appArg!
      if let some v ← observing? (view F x arg) then
        return ← mkAppM ``Formula.focus #[v,h]
      return ← mkAppM ``Formula.comp #[← code F hs x arg,h]
  let y ← expose y
  let decl := y.getAppFn.constName?.getD .anonymous
  let sub := code F hs x
  if !y.containsFVar x.fvarId! || projection x y then return ← fixed F x y
  if decl == ``Prod.mk then
    return ← mkAppM ``Formula.pair #[← sub y.appFn!.appArg!,← sub y.appArg!]
  if isProj y then
    let a := y.appArg!
    if a.isAppOf ``Cost.read && decl == ``Prod.fst then
      return ← select F x a.appFn!.appFn!.appArg! a.appFn!.appArg! a.appArg! sub
    if !a.isAppOf ``ite && !a.isAppOf ``Option.getD && !isProj a then
      if let some body ← unfoldDefinition? a then return ← sub (mkApp y.appFn! body)
    let head := if decl == ``Prod.fst then ``Formula.left else ``Formula.right
    return ← mkAppM head #[← scalar F (← inferType y),← sub a]
  if decl == ``Array.size then
    return ← mkAppM ``Formula.length #[← view F x y.appArg!]
  if decl == ``Option.getD && y.appFn!.appArg!.isAppOf ``GetElem?.getElem? then
    let z := y.appFn!.appArg!
    return ← select F x z.appFn!.appArg! z.appArg! y.appArg! sub
  if decl == ``Bool.not then return ← mkAppM ``Formula.neg #[← sub y.appArg!]
  if decl == ``Bool.toNat then return ← mkAppM ``Formula.toNat #[← sub y.appArg!]
  if let some op := ops.lookup decl then
    return ← mkAppM op #[← sub y.appFn!.appArg!,← sub y.appArg!]
  if decl == ``ite then
    let args := y.getAppArgs
    let test := args[1]!
    let dec := args[2]!
    let flag ← sub (mkApp2 (mkConst ``Decidable.decide) test dec)
    let yes ← sub args[3]!
    let no ← sub args[4]!
    return ← mkAppOptM ``Formula.ite
      #[some F,none,none,none,none,none,some (← mkLambdaFVars #[x] test),none,
        some (← mkLambdaFVars #[x] dec),some flag,some yes,some no]
  if decl == ``Decidable.decide then
    let t := y.appFn!.appArg!
    if t.isAppOf ``Eq && t.appArg!.isConstOf ``Bool.true then
      return ← mkAppM ``Formula.isTrue #[← sub t.appFn!.appArg!]
    if let some cmp := comps.lookup (t.getAppFn.constName?.getD .anonymous) then
      return ← mkAppM cmp #[← sub t.appFn!.appArg!,← sub t.appArg!]
    throwError "Expected a scalar comparison, got {t}"
  if let some body ← unfoldDefinition? y then return ← sub body
  throwError "Unsupported scalar subexpression {y}"

private def close (g : MVarId) (hs : Array Expr) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Formula do throwError "Expected a fixed Formula"
  let F := t.getAppArgs[0]!
  let X := t.getAppArgs[3]!
  let result ← withLocalDeclD `x X fun x => code F hs x (mkApp t.appArg! x)
  unless ← g.checkedAssign result do
    throwError "The generated scalar formula has type {← inferType result} instead of {t}"

elab "fixed_formula" : tactic => liftMetaFinishingTactic fun g => close g #[]

elab "fixed_formula" " [" ts:term,* "]" : tactic => withMainContext do
  let hs ← ts.getElems.mapM fun t => do instantiateMVars (← elabTerm t none)
  liftMetaFinishingTactic fun g => close g hs

end GMP.Near.Fixed.Compile
