import WLMI.Products.RowsOf
import WLMI.Language.MeasuredTables

/-! # Costed address arithmetic -/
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

variable {X : Type} {f g : X → ℕ}

def subC (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x - g x) (a+b+1+2) := (p.pair q).seq (atom .nsub)
def mulC (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x * g x) (a+b+1+2) := (p.pair q).seq (atom .nmul)
def divC (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x / g x) (a+b+1+2) := (p.pair q).seq (atom .ndiv)
def modC (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x % g x) (a+b+1+2) := (p.pair q).seq (atom .nmod)
def lessC (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x < g x)) (a+2+1+2+b+1+2) :=
  natLE (nadd p (atom .oneNat)) q
def finC {g : X → Fin n} (p : Build K g a) :
    Build K (fun x => (g x).val) (a+2) := p.seq (atom .val)
def addrC (hp : 0 < n) (p : Build K f a) :
    Build K (fun x => addr hp (f x)) (a+12) := p.seq (addrCode hp)

mirror_code WLMI.Design.Power.subC
mirror_code WLMI.Design.Power.mulC
mirror_code WLMI.Design.Power.divC
mirror_code WLMI.Design.Power.modC
mirror_code WLMI.Design.Power.lessC
mirror_code WLMI.Design.Power.finC
mirror_code WLMI.Design.Power.addrC

open Lean Elab Tactic Meta in
elab "indexNode" : tactic => liftMetaTactic fun goal => do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Build do failure
  let args := ty.getAppArgs
  let f := args[args.size-2]!
  let .lam _ _ t _ := f.consumeMData | failure
  let t := t.consumeMData.headBeta.consumeMData
  let op := t.getAppFn.constName?.getD .anonymous
  let act (n : Lean.Name) := goal.applyConst n
  if t.isBVar then failure
  else if op == ``HSub.hSub then act ``subC
  else if op == ``HMul.hMul then act ``mulC
  else if op == ``HDiv.hDiv then act ``divC
  else if op == ``HMod.hMod then act ``modC
  else if op == ``Decidable.decide then act ``lessC <|> act ``natLE
  else if op == ``Fin.val then act ``finC
  else if op == ``addr then act ``addrC
  else failure

macro "indexes" : tactic => `(tactic|
  repeat' first
    | indexNode
    | scalarNode
    | exact atom .fst
    | exact atom .snd
    | exact atom .copy
    | exact atom .nil
    | exact atom .nzero
    | exact atom .oneNat
    | exact atom .kzero
    | exact atom .kone
    | exact atom .yes
    | exact atom .no
    | apply Build.read
    | apply natural)

end Power
end WLMI.Design
