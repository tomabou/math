import WLMI.ColorHeight.ClockRules
import WLMI.Delay.RapidParameter

/-! # A structural derivation of polynomial upper bounds for the clock expressions

Each call generates a proof from the rules in `Cap`. It unfolds the clock definitions
until it reaches a fixed-rate operation, a projection of a sample or a numeric constant.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits

theorem Cap.length {f : Sample → ℕ} (h : Cap f) : Cap fun x => Rapid.length (f x) :=
  let z := (Cap.const 4).mul h
  (z.clog.add (Cap.const 1)).mul z.padded

open Lean Meta Elab Tactic in
elab "clock_bound" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt := (← instantiateMVars (← goal.getType)).consumeMData
  unless tgt.isAppOf ``Cap do throwError "expected Cap"
  let pf ← withLocalDeclD `x (mkConst ``Sample) fun x => do
    let rec go (fuel : Nat) (expr : Expr) : MetaM Expr := do
      let fuel+1 := fuel | throwError "clock expression too deep"
      let z := expr.consumeMData.headBeta.consumeMData
      if !z.containsFVar x.fvarId! then return mkApp (mkConst ``Cap.const) z
      if z.isLet then return ← go fuel (z.letBody!.instantiate1 z.letValue!)
      if z.isAppOf ``Sample.n then return mkConst ``Cap.n
      if z.isAppOf ``Sample.r then return mkConst ``Cap.r
      if z.isAppOf ``Sample.L then return mkConst ``Cap.L
      if z.isAppOf ``Sample.i then return mkConst ``Cap.i
      if z.isAppOf ``Sample.b then return mkConst ``Cap.b
      if z.isAppOf ``Height.Gauge.loss then return mkConst ``Cap.loss
      let fn := fun e : Expr => mkLambda `x .default (mkConst ``Sample) (e.abstract #[x])
      let b := z.appArg!
      let a := if z.getAppNumArgs < 2 then b else z.appFn!.appArg!
      if z.isAppOf ``HAdd.hAdd || z.isAppOf ``HMul.hMul || z.isAppOf ``Max.max then
        let op := if z.isAppOf ``HAdd.hAdd then ``Cap.add else
          if z.isAppOf ``HMul.hMul then ``Cap.mul else ``Cap.sup
        return mkApp4 (mkConst op) (fn a) (fn b) (← go fuel a) (← go fuel b)
      if z.isAppOf ``HSub.hSub || z.isAppOf ``HDiv.hDiv then
        let op := if z.isAppOf ``HSub.hSub then ``Cap.sub else ``Cap.div
        return mkApp3 (mkConst op) (fn a) (← go fuel a) (fn b)
      if z.isAppOf ``HPow.hPow then
        if !b.containsFVar x.fvarId! then
          return mkApp3 (mkConst ``Cap.pow) (fn a) (← go fuel a) b
        if b.isAppOf ``Nat.clog then
          return mkApp2 (mkConst ``Cap.padded) (fn b.appArg!) (← go fuel b.appArg!)
        throwError "variable exponent in {z}"
      for (f,c) in [(``MM.root,``Cap.root),(``MM.scale,``Cap.scale),
          (``LV.logR,``Cap.log),(``Rapid.length,``Cap.length),
          (``Nat.clog,``Cap.clog),(``Chase.size,``Cap.chase)] do
        if z.isAppOf f then return mkApp2 (mkConst c) (fn b) (← go fuel b)
      if z.isAppOf ``Gauss.stretch then
        let c := if ← isDefEq z.getAppArgs[0]! (mkNatLit 2) then ``Cap.square else ``Cap.sharp
        return mkApp3 (mkConst c) (fn b) a (← go fuel b)
      let some y ← unfoldDefinition? z | throwError "no polynomial rule for {z}"
      go fuel y
    go 256 (mkApp tgt.appArg! x)
  unless ← isDefEq (← inferType pf) tgt do throwError "clock rule failed to match {tgt}"
  goal.assign pf
  replaceMainGoal []

end WLMI.ThreadBits.Digits
