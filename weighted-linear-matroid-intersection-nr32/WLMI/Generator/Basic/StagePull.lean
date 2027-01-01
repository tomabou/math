import WLMI.Generator.Basic.StageTactic

/-! # Moving interfaces into the local context of a generation loop -/
namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

partial def passProof (h t p : Expr) : MetaM Expr := withIncRecDepth do
  let t := head t
  let n := cname t
  if n == ``True then return mkConst ``True.intro
  if n == ``And then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let x ← passProof (mkApp3 (mkConst ``And.left) a b h) a p
    let y ← passProof (mkApp3 (mkConst ``And.right) a b h) b p
    return mkApp4 (mkConst ``And.intro) (← inferType x) (← inferType y) x y
  if isRecord n then return ← passProof h (← guarded t) p
  if [``Makes,``Emits,``Coins].contains n then return ← mkAppM ``Makes.pull #[h,p]
  let op := n ++ `pull
  if n != .anonymous && (← getEnv).contains op then return ← mkAppM op #[h,p]
  throwError "unsupported projection {t}"

def pass (h p : Expr) : MetaM Expr := do
  let t := head (← inferType h)
  let r ← passProof h t p
  unless isRecord (cname t) do return r
  let d ← inferType p
  unless d.isAppOf ``Pull do throwError "expected pull proof, got {d}"
  let D := d.appFn!.appArg!
  let j := d.appArg!
  withLocalDeclD `i (mkApp (mkConst ``Zone.ι) D) fun i => do
    let mut z := mkApp t.getAppFn D
    for a in t.getAppArgs[1:] do
      z := mkApp z (← mkLambdaFVars #[i] (head (mkApp a (mkApp j i))))
    return mkApp2 (mkConst ``id [0]) z r

elab "lift_stage " h:term:max " along " p:term:max : term => do
  let a ← Term.elabTerm h none
  let b ← Term.elabTerm p none
  pass (← instantiateMVars a) (← instantiateMVars b)

end WLMI.Setup.Derive
