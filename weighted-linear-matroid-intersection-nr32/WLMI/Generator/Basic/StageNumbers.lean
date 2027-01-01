import WLMI.Generator.Basic.StageBase

/-! # Recognizing size expressions in uniform construction proofs -/

namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

def appNum (op : Name) : Option Name := do
  if [``HAdd.hAdd,``Nat.add,``Add.add].contains op then return ``Ix.add
  if [``HSub.hSub,``Nat.sub,``Sub.sub].contains op then return ``Ix.sub
  if [``HMul.hMul,``Nat.mul,``Mul.mul].contains op then return ``Ix.mul
  if [``HDiv.hDiv,``Nat.div,``Div.div].contains op then return ``Ix.div
  if [``HMod.hMod,``Nat.mod,``Mod.mod].contains op then return ``Ix.mod
  if [``Min.min,``Nat.min].contains op then return ``Ix.min
  if [``Max.max,``Nat.max].contains op then return ``Ix.max
  if op == ``Nat.clog then return ``Ix.clog
  none

def isPow (op : Name) := [``HPow.hPow,``Nat.pow,``Pow.pow].contains op

def expand (x : Expr) : MetaM Expr := do
  let h := x.getAppFn
  unless h.isConst do throwError "not a definition at {x}"
  let c ← getConstInfo h.constName!
  if let some v := c.value? true then
    return head ((v.instantiateLevelParams c.levelParams h.constLevels!).beta x.getAppArgs)
  throwError "not a definition at {x}"

def guarded (x : Expr) : MetaM Expr := do
  let f ← expand x
  if f == x then throwError "stuck at {x}"
  return f

def Env.knownEq? (ρ : Env) (x : Expr) : MetaM (Option Expr) := do
  if let some p := ρ.known? x then return some p
  for y in ρ.xs, p in ρ.hs do
    if cname y == cname x && y.getAppFn == x.getAppFn &&
        (← if ρ.delta.isEmpty then withReducible (isDefEq x y) else isDefEq x y) then
      return some p
  return none

def project? (x : Expr) : MetaM (Option Expr) := do
  let .proj n i arg := x.getAppFn | return none
  let obj ← whnf arg
  let .const k _ := obj.getAppFn | return none
  let .ctorInfo c ← getConstInfo k | return none
  if c.induct != n then return none
  let some field := obj.getAppArgs[c.numParams+i]? | return none
  return some (head (mkAppN field x.getAppArgs))

end WLMI.Setup.Derive
