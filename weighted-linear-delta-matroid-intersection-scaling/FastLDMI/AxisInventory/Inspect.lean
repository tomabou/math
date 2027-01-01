import FastLDMI.AxisInventory.Coverage
import FastLDMI.AxisInventory.Keys

/-! Construction of ordinary constructor proofs for the four large input and output trees. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

open Lean Elab Tactic Meta

private def lookup (d : Expr) (I : Expr) : MetaM Expr := do
  let table := #[``publicWidth, ``privateLeftWidth, ``privateRightWidth,
    ``publicLeftWidth, ``publicRightWidth, ``leftSideWidth,
    ``rightSideWidth, ``sidesWidth, ``privatePairWidth,
    ``dummiesWidth, ``basisWidth, ``slotsWidth,
    ``bankWidth, ``auxWidth, ``verticesWidth,
    ``pairVerticesWidth, ``labelsWidth, ``termsWidth]
  for name in table do
    let p := mkAppN (mkConst name) d.getAppArgs
    let t ← inferType p
    if ← isDefEq I t.appArg! then return p
  throwError "missing offset header for {I}"

private def expose (e : Expr) : MetaM Expr :=
  withConfig (fun c => {c with iota := false}) (whnf e)

/-- The engine constructs applications of `Ready` constructors and
`transported`. In particular, it also descends through value casts made by
`Prog.congr`. Sharing subproofs is only an elaboration optimization. -/
private def proveReady (d : Expr) : ℕ → Expr → StateRefT (ExprMap Expr) MetaM Expr
  | 0, _ => throwError "offset proof depth exhausted"
  | fuel+1, t => do
    if let some h := (← get).get? t then return h
    let w ← expose t
    let a := w.getAppArgs
    let h ← match w.getAppFn.constName? with
    | some ``Code.atom => do
      let z ← expose a.back!
      let p ← if z.isAppOf ``Atom.right then
        lookup d z.getAppArgs[3]!
      else pure (mkConst ``True.intro)
      pure (mkAppN (mkConst ``Ready.atom) (#[d] ++ a ++ #[p]))
    | some ``Code.reciprocal => pure (mkAppN (mkConst ``Ready.reciprocal) (#[d] ++ a))
    | some name => do
      let (intro, num) ← match name with
      | ``Code.pair => pure (``Ready.pair, 2)
      | ``Code.seq => pure (``Ready.seq, 2)
      | ``Code.cond => pure (``Ready.cond, 3)
      | ``Code.casesOpt => pure (``Ready.casesOpt, 3)
      | ``Code.casesSum => pure (``Ready.casesSum, 3)
      | ``Code.tab => pure (``Ready.tab, 1)
      | ``Code.scan => pure (``Ready.scan, 2)
      | _ => throwError "unknown code constructor {name}"
      let mut args := #[d] ++ a
      if name == ``Code.casesSum then args := args.push (← lookup d a[5]!)
      for i in [a.size-num:a.size] do args := args.push (← proveReady d fuel a[i]!)
      pure (mkAppN (mkConst intro) args)
    | none => do
      let .proj ``Prog 0 x := w | throwError "expected program projection"
      let u ← expose x
      unless u.isAppOf ``Eq.rec do throwError "expected transport of program"
      let v := u.getAppArgs
      let p := v[3]!
      let tp ← expose (← inferType p)
      unless tp.isAppOf ``Prog do throwError "expected program"
      let h ← proveReady d fuel (.proj ``Prog 0 p)
      pure (mkAppN (mkConst ``transported) (#[d] ++ tp.getAppArgs ++ #[p,v[4]!,v[5]!,h]))
    modify (fun m => m.insert t h)
    return h

def inventory : TacticM Unit :=
  closeMainGoalUsing `inventory fun goal _ => do
    let t ← instantiateMVars goal
    unless t.isAppOf ``Ready do throwError "expected coverage goal"
    let a := t.getAppArgs
    (proveReady a[0]! 256 a.back!).run' {}

end FastLDMI.AxisInventory
