import GMP.Structures.Move
import Lean

/-!
# Synthesis of view and ownership proofs

All generated terms are ordinary applications of the structural
lemmas in the cost language. The procedure fails on an expression
that requires two copies of the same array.
-/

namespace GMP.CostProof

open Lean Meta

/-- Reduce only administrative redexes. Arithmetic stays visible. -/
partial def expose (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isLet then return ← expose (← zetaReduce e (zetaDelta := false))
  if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then
    let p ← expose e.appArg!
    if p.isAppOf ``Prod.mk then
      return ← expose (if e.isAppOf ``Prod.fst then p.appFn!.appArg! else p.appArg!)
    return mkApp e.appFn! p
  return e

def prodTy (a b : Expr) : MetaM Expr := mkAppM ``Prod #[a,b]

def parts (ty : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf ty
  unless t.isAppOf ``Prod do throwError "Expected a pair, got {ty}"
  return (t.appFn!.appArg!, t.appArg!)

private def givenScalar (F ty : Expr) : MetaM (Option Expr) := do
  for l in (← getLCtx) do
    if l.isImplementationDetail then continue
    let a := l.type
    if a.isAppOfArity ``Cost.Scalar 2 then
      if (← isDefEq a.appArg! ty) && (← isDefEq a.appFn!.appArg! F) then return some l.toExpr
  return none

partial def scalar (F ty : Expr) : MetaM Expr := do
  if ← withReducible <| isDefEq F ty then
    return ← mkAppOptM ``Cost.Scalar.field #[some F]
  let t ← whnf ty
  if t.isConstOf ``Nat then return ← mkAppOptM ``Cost.Scalar.index #[some F]
  if t.isConstOf ``Bool then return ← mkAppOptM ``Cost.Scalar.bit #[some F]
  if t.isConstOf ``Unit then return ← mkAppOptM ``Cost.Scalar.unit #[some F]
  if t.isAppOf ``Prod then
    return ← mkAppM ``Cost.Scalar.pair #[← scalar F t.appFn!.appArg!, ← scalar F t.appArg!]
  if let some h ← givenScalar F ty then return h
  throwError "No scalar rule for {ty}"

partial def view (F x y : Expr) (fromTy : Option Expr := none) : MetaM Expr := do
  let T ← match fromTy with
    | none => inferType x
    | some T => pure T
  let y ← expose y
  if x == y then return ← mkAppOptM ``Cost.View.arg #[some F,some T]
  if !y.containsFVar x.fvarId! then
    let h ← scalar F (← inferType y)
    return ← mkAppOptM ``Cost.View.lit #[some F,some T,none,some h,some y]
  if y.isAppOf ``Prod.fst || y.isAppOf ``Prod.snd then
    let op := if y.isAppOf ``Prod.fst then ``Cost.View.fst else ``Cost.View.snd
    return ← mkAppM op #[← view F x y.appArg! (some T)]
  if y.isAppOf ``Prod.mk then
    return ← mkAppM ``Cost.View.pair #[← view F x y.appFn!.appArg! (some T),
      ← view F x y.appArg! (some T)]
  if let some b ← unfoldDefinition? y then return ← view F x b (some T)
  throwError "Not a projection or a fixed scalar: {y}"

private partial def path (x y : Expr) (ks : List Bool := []) : MetaM (List Bool) := do
  let y ← expose y
  if x == y then return ks
  if y.isAppOf ``Prod.fst then return ← path x y.appArg! (false::ks)
  if y.isAppOf ``Prod.snd then return ← path x y.appArg! (true::ks)
  if let some b ← unfoldDefinition? y then return ← path x b ks
  throwError "Only a projected component can be moved: {y}"

private def extract (F T : Expr) : List Bool → MetaM Expr
  | [] => mkAppOptM ``Cost.Move.consume #[some F,some T]
  | b::ks => do
    let (l,r) ← parts T
    let h ← extract F (if b then r else l) ks
    let op := if b then ``Cost.Move.useRight else ``Cost.Move.useLeft
    mkAppOptM op #[some F,none,none,none,some (if b then l else r),none,some h]

/-- Pull through a tuple, preserving all still available projections. -/
private partial def collect (F T x y : Expr) : MetaM Expr := do
  let y ← expose y
  let u ← inferType y
  if let some h ← observing? (scalar F u) then
    return ← mkAppM ``Cost.Move.save #[h, ← view F x y (some T)]
  let t ← whnf u
  if t.isAppOf ``Prod then
    let l ← collect F T x (← mkAppM ``Prod.fst #[y])
    let (U,_) ← parts (← inferType l).getAppArgs[2]!
    let r ← collect F U x (← mkAppM ``Prod.snd #[y])
    return ← mkAppM ``Cost.Move.gather #[l,r]
  let h ← extract F T (← path x y)
  let (_,v) ← parts (← inferType h).getAppArgs[2]!
  unless ← isDefEq v u do throwError "An array would be copied twice: {y}"
  return h

def move (F x y : Expr) : MetaM Expr := do
  let T ← inferType x
  let y ← expose y
  if y == x then return ← mkAppOptM ``Cost.Move.arg #[some F,some T]
  if let some h ← observing? (scalar F (← inferType y)) then
    return ← mkAppM ``Cost.Move.take #[h,← view F x y]
  let h ← collect F T x y
  mkAppM ``Cost.Move.finish #[h]

end GMP.CostProof
