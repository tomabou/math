import WLMI.Uniformity.TwinStatic

/-!
# Coherence of a family

`coherent% p` means that instantiations of `p` are related syntactic programs
for every pair of fields and every relation on their scalar types.
`together` composes proofs by the same rules used by `mirror_code`.
-/

namespace WLMI.Twin.Derive
open Lean Meta Elab Tactic

def starting (a b R : Expr) : Env :=
  let f := fun w => mkApp (mkConst ``World.El) w
  (({} : Env).push a b none).push (f a) (f b) R

elab "coherent% " v:term:max : term => do
  let p ← Term.elabTerm v none
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let W := mkConst ``World
  withLocalDeclD `A W fun a => withLocalDeclD `B W fun b => do
    let f := fun w => mkApp (mkConst ``World.El) w
    withLocalDeclD `R (mkApp2 (mkConst ``Link) (f a) (f b)) fun R => do
      let prop ← judgment (starting a b R) (p.beta #[a])
      mkForallFVars #[a,b,R] prop

partial def takeLeft (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  if t.isForall then
    return ← forallTelescope t fun args b => do
      let mut e ← takeLeft b
      for _ in args do e := e.appFn!
      return e
  unless t.isApp && t.appFn!.isApp do throwError "expected a relation, got {t}"
  let a := t.appFn!.appArg!.consumeMData
  if a.isAppOf ``Model.Build.program || a.isAppOf ``Model.Meter.program then return a.appArg!
  return a

elab "together" "[" args:term,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let (vars,g) ← goal.introN 3
  g.withContext do
    let #[a,b,R] := vars.map mkFVar | throwError "expected a family"
    let mut ρ := starting a b R
    for arg in args.getElems do
      let h ← Term.elabTerm arg none
      Term.synthesizeSyntheticMVarsNoPostponing
      let pr := mkApp3 (← instantiateMVars h) a b R
      let t ← inferType pr
      let x ← takeLeft t
      ρ := ρ.push x (ρ.swap x) pr
    let e ← takeLeft (← g.getType)
    let ans ← witness ρ e
    g.checkNotAssigned `together
    unless ← isDefEq (← inferType ans) (← g.getType) do
      throwError "coherence proof gives {← inferType ans}, expected {← g.getType}"
    g.assign ans
    replaceMainGoal []

end WLMI.Twin.Derive
