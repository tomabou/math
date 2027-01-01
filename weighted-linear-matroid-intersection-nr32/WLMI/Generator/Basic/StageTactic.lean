import WLMI.Generator.Basic.StageRecord

/-! # Using generation witnesses inside induction steps -/
namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

open Elab Tactic

def point (ρ : Env) (x : Expr) := head (mkApp x ρ.idx)
def strip (x : Expr) :=
  let x := head x
  if x.isAppOf ``Twin.tree || x.isAppOf ``Twin.draw then head x.appArg! else x

def isRecord (n : Name) := `WLMI.Setup.Records |>.isPrefixOf n

def enter (ρ : Env) (u : Expr) : MetaM Env := do
  let t := head (← instantiateMVars (← inferType u))
  let n := cname t
  if n == ``Allows then return ρ.pushWide (point ρ t.appArg!) u
  if n == ``Short then return ρ.pushShort (point ρ t.appArg!) u
  if t.isForall then
    let pr := mkApp u ρ.idx
    let s := head (← inferType pr)
    let ρ := ρ.push s pr
    if s.isAppOf ``Ne then return ρ.push (mkNot (← mkEq s.appFn!.appArg! s.appArg!)) pr
    return ρ
  unless t.isApp do throwError "expected generation witness, got {t}"
  let x := point ρ t.appArg!
  if n == ``Ix && x.isAppOf ``Fin.val then return (ρ.push x u).push (head x.appArg!) u
  if n == ``Ix || isRecord n then return ρ.push x u
  if n == ``Launch then
    let b := strip x
    return ρ.push (head b.appArg!) u
  if n == ``Emits || n == ``Coins || n == ``Makes then
    let b := strip x
    let ρ := ρ.push b u
    if b.isAppOf ``Build.program || b.isAppOf ``Meter.program then return ρ.push (head b.appArg!) u
    return ρ
  throwError "unexpected generation hypothesis {t}"

def genGoal (t : Expr) (data : Array Expr) (ds : Array Name) : MetaM Expr := do
  let t := head t
  let n := cname t
  let C := t.getAppArgs[0]!
  withLocalDeclD `i (mkApp (mkConst ``Zone.ι) C) fun i => do
    let ρ : Env := {zone := C,idx := i,delta := ds}
    let ρ ← data.foldlM enter ρ
    let x := point ρ t.appArg!
    if n == ``Allows then return ← wide ρ x
    if n == ``Short then return ← short ρ x
    if n == ``Ix || isRecord n then return ← witness ρ x
    if n == ``Launch then return ← witness ρ (strip x).appArg!
    if n == ``Emits || n == ``Coins || n == ``Makes then return ← witness ρ (strip x)
    throwError "unexpected generation goal {t}"

def solveGen (hs : Array Term) (ds : Array Ident) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let ns ← ds.mapM (fun d => resolveGlobalConstNoOverload d)
  let xs ← hs.mapM fun u => do instantiateMVars (← elabTerm u none)
  let p ← genGoal t xs ns
  if !(← isDefEq t (← inferType p)) then
    throwError "mismatch at {t}\ngenerated {← inferType p}"
  goal.assign p
  replaceMainGoal []

elab "generate_from " "[" hs:term,* "]" : tactic => solveGen hs.getElems #[]
elab "generate_open " "[" ds:ident,* "]" " using " "[" hs:term,* "]" : tactic =>
  solveGen hs.getElems ds.getElems

end WLMI.Setup.Derive
