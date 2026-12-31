import Rank2.Auto.Choice
import Rank2.Auto.Fees
import Rank2.Auto.Addition
import Lean.Elab.Tactic

/-!
Reify source expressions by composing the simulation lemmas. This is
an elaborator, not a computation on an instance. The kernel checks the
resulting definition with its output and cost correspondence.
-/
set_option autoImplicit false
namespace Rank2.Online.Auto
open Lean Meta Elab Tactic

private def primitive (p : Name) : Option Name :=
  if p.getPrefix == `Rank2.Code then
    some (`Rank2.Online.EC ++ p.getString!.toName)
  else if p.getPrefix == `Rank2.Internal.PowerF then
    some (`Rank2.Online.EP ++ p.getString!.toName)
  else if p.getPrefix == `Rank2.Large.Flow then
    if [`Rank2.Large.Flow.ret, `Rank2.Large.Flow.exec, `Rank2.Large.Flow.note].contains p then
      some (`Rank2.Online.EF ++ p.getString!.toName)
    else some (`Rank2.Online.Auto ++ p.getString!.toName)
  else none

private def source? (t : Expr) : Option Expr :=
  let t := t.consumeMData
  if t.isAppOfArity ``EC 5 || t.isAppOfArity ``EF 6 then
    t.getAppArgs[t.getAppNumArgs-3]?
  else if t.isAppOfArity `Rank2.Online.EP 2 then t.getAppArgs[1]?
  else if t.isAppOf ``EF' then t.getAppArgs[t.getAppNumArgs-4]?
  else none

private def statement (g : MVarId) : MetaM Expr :=
  do return (← instantiateMVars (← g.getType)).consumeMData

private def rules (args : Array Expr) : MetaM (Array (Name × Expr)) :=
  args.mapM fun e => do
    let t ← inferType e
    forallTelescopeReducing t fun _ u => do
      let some p := source? u |
        throwError "an online rule should produce an evaluator, found {u}"
      return (p.getAppFn.constName?.getD .anonymous, e)

private def applyRule (g : MVarId) (p : Expr) (entries : Array (Name × Expr)) :
    TacticM (List MVarId) := g.withContext do
  let mut u := p
  for _ in [:64] do
    u := (← whnfCore u).consumeMData
    let k := u.getAppFn.constName?.getD .anonymous
    for (key,r) in entries do
      if key == k then
        if let some v ← observing? (g.apply r) then return v
    if (← statement g).isAppOf ``EC then
      if k == ``ite then return ← g.applyConst ``EC.branchI
      if k == ``dite then return ← g.applyConst ``EC.branchD
    if let some z := primitive k then
      if (← getEnv).contains z then
        return ← g.applyConst z
    let some v ← unfoldDefinition? u | break
    u := v
  throwError "no evaluator for {u} in {p}"


private def derive (entries : Array (Name × Expr)) (g : MVarId) :
    ℕ → TacticM Unit
  | 0 => throwError "nesting limit in the source expression"
  | fuel+1 => g.withContext do
    if ← g.isAssigned then return
    let t ← statement g
    if t.isForall then
      let (_,g') ← g.intros
      derive entries g' fuel
    else if let some p := source? t then
      let gs ← applyRule g p entries
      for z in gs do
        if (← statement z).isForall || (source? (← statement z)).isSome then
          derive entries z fuel
      for z in gs do
        if !(← z.isAssigned) then derive entries z fuel
    else if ← isProp t then
      let gs ← evalTacticAt (← `(tactic| first | decide | (apply of_decide_eq_true; rfl) | assumption | (simp only [autoParam,feeFin,feeUnit,feeBool,feeSet,feeOpt,feeProd,feeSum]; omega) | omega)) g
      unless gs.isEmpty do throwError "remaining budget obligations for {t}"
    else
      throwError "unresolved argument to evaluator, expected {t}"

private def emit (xs : Array Syntax) : TacticM Unit := withMainContext do
  let es ← xs.mapM (fun x => elabTerm x none)
  let entries ← rules es
  let g ← getMainGoal
  if (← statement g).isAppOf `Rank2.Online.EP then
    derive entries g 256
    replaceMainGoal []
    return
  let gs ← g.applyConst (if (← statement g).isAppOf ``EC then ``EC.up else ``up)
  for z in gs do
    if (source? (← statement z)).isSome then derive entries z 256
  for z in gs do
    if !(← z.isAssigned) then derive entries z 256
  replaceMainGoal []

syntax "emit_ec" ("[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| emit_ec [$rs,*]) => emit (rs.getElems.map (·.raw))
  | `(tactic| emit_ec) => emit #[]

syntax "emit_ef" ("[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| emit_ef [$rs,*]) => emit (rs.getElems.map (·.raw))
  | `(tactic| emit_ef) => emit #[]

syntax "emit_ep" ("[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| emit_ep [$rs,*]) => emit (rs.getElems.map (·.raw))
  | `(tactic| emit_ep) => emit #[]

end Rank2.Online.Auto

