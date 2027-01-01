import PfaffianRecognition.UniformSyntax
import Lean.Elab.Tactic.Basic

/-!
# Reading an instruction tree

A proof-producing tactic. Every output is composed of the constructor rules
for uniform families, elementary dimension arithmetic and local hypotheses.
-/
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank

private theorem constBound (x : ℕ) : PBound Dim.size (fun _ => x) := .const x

private theorem addBound {f g : Dim → ℕ} (a : PBound Dim.size f) (b : PBound Dim.size g) :
    PBound Dim.size (fun d => f d + g d) := a.add b

private theorem mulBound {f g : Dim → ℕ} (a : PBound Dim.size f) (b : PBound Dim.size g) :
    PBound Dim.size (fun d => f d * g d) := a.mul b

open Lean Meta Elab Tactic
private structure Result where
  value : Expr
  proof : Expr

private def fromLocal (d v : Expr) (property : Name) : MetaM (Option Result) := do
  for l in ← getLCtx do
    let t := (← instantiateMVars l.type).headBeta.consumeMData
    if t.isAppOf property then
      let f := t.appArg!
      if ← isDefEq v (mkApp f d) then return some ⟨mkApp f d, l.toExpr⟩
  return none

private def combine (d : Expr) (name : Name) (a b : Result) : MetaM Expr := do
  let x ← mkLambdaFVars #[d] a.value
  let y ← mkLambdaFVars #[d] b.value
  return mkApp4 (mkConst name) x y a.proof b.proof

private def bound (d x : Expr) (fuel : ℕ) : MetaM Result := do
  match fuel with
  | 0 => throwError "dimension expression too deep"
  | k+1 =>
    let x := x.headBeta
    if !x.containsFVar d.fvarId! then
      return ⟨x, mkApp (mkConst ``constBound) x⟩
    if let some p ← fromLocal d x ``PBound then return p
    if x.isAppOf ``HAdd.hAdd || x.isAppOf ``HMul.hMul ||
        x.isAppOf ``Nat.add || x.isAppOf ``Nat.mul then
      let a ← bound d x.appFn!.appArg! k
      let b ← bound d x.appArg! k
      let h := if x.isAppOf ``HAdd.hAdd || x.isAppOf ``Nat.add then ``addBound else ``mulBound
      return ⟨x, ← combine d h a b⟩
    let y ← whnf x
    if x != y then return ← bound d y k
    throwError "missing dimension bound for {x}"

private def traceTree (d v : Expr) (fuel : ℕ) : MetaM Result := do
  match fuel with
  | 0 => throwError "instruction tree too deep"
  | k+1 =>
    let w ← whnf v
    if v.isAppOf ``BoundedRank.Code.rec && w.isAppOf ``Tree.pair then
      if let some r ← fromLocal d v ``Uniform then return r
    if w.isAppOf ``Tree.pair then
      let a ← traceTree d w.appFn!.appArg! k
      let b ← traceTree d w.appArg! k
      return ⟨mkApp2 (mkConst ``Tree.pair) a.value b.value, ← combine d ``Uniform.pair a b⟩
    if w.isAppOf ``Tree.tag then
      let o ← whnf w.appArg!
      if o.containsFVar d.fvarId! then throwError "size-dependent opcode {o}"
      return ⟨mkApp (mkConst ``Tree.tag) o, mkApp (mkConst ``Uniform.tag) o⟩
    if w.isAppOf ``Tree.nat then
      let r ← bound d w.appArg! 100
      let f ← mkLambdaFVars #[d] r.value
      return ⟨mkApp (mkConst ``Tree.nat) r.value, mkApp2 (mkConst ``Uniform.nat) f r.proof⟩
    if let some r ← fromLocal d v ``Uniform then return r
    let body := if v.isApp then v.appArg! else v
    throwError "missing subprogram lemma for {body}"

elab "trace_tree" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  unless t.isAppOf ``Uniform do throwError "expected a Uniform goal, got {t}"
  let p ← withLocalDeclD `d (mkConst ``Dim) fun d => do
    traceTree d (mkApp t.appArg! d) 2048
  if p.proof.hasLooseBVars then throwError "unexpected open proof"
  unless ← isDefEq (← inferType p.proof) t do
    throwError "the reconstructed instruction tree differs from the goal"
  unless ← g.checkedAssign p.proof do throwError "invalid context for instruction tree"
  replaceMainGoal []

end Pfaffian.Template
