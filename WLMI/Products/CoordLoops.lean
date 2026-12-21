import WLMI.Products.AmplifiedMap

/-! # Mixed-radix conversion in both directions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

open Lean Elab Tactic Meta in
elab "radixNode" : tactic => liftMetaTactic fun goal => do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Build do failure
  let args := ty.getAppArgs
  let f := args[args.size-2]!
  let .lam _ _ t _ := f.consumeMData | failure
  let t := t.consumeMData.headBeta.consumeMData
  let op := t.getAppFn.constName?.getD .anonymous
  if op == ``digit then goal.applyConst ``digitC
  else if op == ``HPow.hPow then goal.applyConst ``partC <|> goal.applyConst ``powC
  else failure

macro "radices" : tactic => `(tactic|
  repeat' first
    | radixNode
    | indexNode
    | scalarNode
    | exact atom .fst
    | exact atom .snd
    | exact atom .copy
    | exact atom .nzero
    | exact atom .oneNat
    | exact atom .kzero
    | exact atom .kone
    | apply Build.read
    | apply natural)

def digitTime (d : ℕ) := 10+d*(300+d*300)

def xCode (d : ℕ) : Build K (fun z : ℕ × ℕ × ℕ × ℕ =>
    xcoord z.1 z.2.1 z.2.2.1 d z.2.2.2) (digitTime d) := by
  apply Build.limit
  · unfold xcoord
    apply sumC
    radices
  · unfold digitTime; ring_nf; omega

def yCode (d : ℕ) : Build K (fun z : ℕ × ℕ × ℕ =>
    ycoord z.1 z.2.1 d z.2.2) (digitTime d) := by
  apply Build.limit
  · unfold ycoord
    apply sumC
    radices
  · unfold digitTime; ring_nf; omega

def addressCode (d : ℕ) : Build K (fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    address z.1 z.2.1 z.2.2.1 d z.2.2.2.1 z.2.2.2.2) (digitTime d) := by
  apply Build.limit
  · unfold address
    apply sumC
    radices
  · unfold digitTime; ring_nf; omega

mirror_code WLMI.Design.Power.xCode
mirror_code WLMI.Design.Power.yCode
mirror_code WLMI.Design.Power.addressCode

end Power
end WLMI.Design
