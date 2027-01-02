import NR15.Run.Quick

open Lean Meta Elab Tactic
namespace NR15.Run.Speed
open NR53

def fixed (F : Expr) (x : Expr) (v : Expr) : MetaM Expr := do
  let t ← mkAppM ``Fixed #[F, ← mkLambdaFVars #[x] v]
  let a ← Compiler.prepare x t
  Compiler.build a 400 v

def hit (e : Expr) : Bool := e.isAppOfArity ``Forest.climb 3

def counted (v : Expr) : Option Expr :=
  v.find? (fun x => hit x && !x.hasLooseBVars && !(x.appFn!.find? hit).isSome &&
    !(x.appArg!.find? hit).isSome)

def build (F : Expr) : Nat → Expr → Expr → Expr → MetaM Expr
 | 0,_,_,_ => throwError "too many counted subexpressions"
 | n+1,x,fee,v => do
   let e ← mkLambdaFVars #[x] fee
   let some w := counted v | return ← mkAppM ``Quick.fixed #[e,← fixed F x v]
   let args := w.getAppArgs
   unless ← isDefEq args[2]! fee do
     throwError "step bound {args[2]!} differs from budget {fee}"
   let a ← fixed F x args[0]!
   let b ← fixed F x args[1]!
   let c ← fixed F x args[2]!
   let p ← mkAppM ``Quick.jump #[e,a,b,c,← mkLambdaFVars #[x] (← mkEqRefl fee)]
   let t ← mkAppM ``Prod #[← inferType x,mkConst ``Nat]
   withLocalDeclD `u t fun u => do
     let l ← mkAppM ``Prod.fst #[u]
     let r ← mkAppM ``Prod.snd #[u]
     let rest := v.replace fun z => if z == w then some r else if z == x then some l else none
     let q ← build F n u (fee.replaceFVar x l) rest
     mkAppM ``Quick.step #[p,q]

elab "quick" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Quick 7 do throwError "Expected Quick"
  let a := t.getAppArgs
  let p ← withLocalDeclD `x a[0]! fun x => do
    let v ← zetaReduce ((mkApp a[6]! x).headBeta)
    build a[2]! 500 x ((mkApp a[5]! x).headBeta) v
  unless ← isDefEq (← inferType p) t do throwError "Unexpected type {← inferType p}"
  closeMainGoal `quick p

end NR15.Run.Speed
