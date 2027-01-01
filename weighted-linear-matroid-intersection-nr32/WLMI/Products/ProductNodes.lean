import WLMI.Products.PoweredCorrect

/-! # Composition rules for the two complete products -/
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
variable {R x y z : ℕ}

variable {X : Type} {hp : 0 < P} {hn : 0 < N}
variable {f g h u₁ u₂ : X → ℕ}

def placeB {A : X → Tab K m n} (P d : ℕ)
    (p : Build K (fun x => (f x,g x,h x,u₁ x,u₂ x,A x)) t) :
    Build K (fun x => place P (f x) (g x) (h x) (u₁ x) (u₂ x) d (A x))
      (t+placeCost d P) := p.seq (placeCode P d)

def amplifyB {V : X → Vec K P} {A : X → Book K N} (hn : 0 < N) (hp : 0 < P) (R d : ℕ)
    (p : Build K (fun x => (h x,f x,A x,V x)) t) :
    Build K (fun x => amplify hn hp (h x) (f x) R d (A x) (V x))
      (t+amplifyCost R d N P) := p.seq (amplifyCode hn hp R d)

def denseB {V : X → Vec K P} {A : X → Tab K N N} (hn : 0 < N) (hp : 0 < P) (d : ℕ)
    (p : Build K (fun x => (h x,f x,A x,V x)) t) :
    Build K (fun x => dense hn hp (h x) (f x) d (A x) (V x))
      (t+denseCost d N P) := p.seq (denseCode hn hp d)

def turnB {A : X → Tab K m n} (p : Build K A t) :
    Build K (fun x => turn (A x)) (t+turnTime m n) := p.seq turnCode

def bookB {A : X → Book K N} (hn : 0 < N) (R : ℕ) (p : Build K A t) :
    Build K (fun x => turnBook hn R (A x)) (t+bookTime N) := p.seq (bookCode hn R)

def undoB {V : X → Vec K P} (hp : 0 < P) (d : ℕ)
    (p : Build K (fun x => (f x,g x,h x,u₁ x,u₂ x,V x)) t) :
    Build K (fun x => undo (m:=m) (n:=n) hp (f x) (g x) (h x) (u₁ x) (u₂ x) d (V x))
      (t+outputCost d m n) := p.seq (undoCode hp m n d)

def togetherB {V W : X → Vec K P} (hp : 0 < P)
    (p : Build K (fun x => (f x,g x,V x,W x)) t) :
    Build K (fun x => togetherVec hp (f x) (g x) (V x) (W x))
      (t+(50+P*900)) := p.seq (togetherCode hp)

def exposedB {V W : X → Vec K P} (hp : 0 < P)
    (p : Build K (fun x => (f x,g x,V x,W x)) t) :
    Build K (fun x => exposed hp (f x) (g x) (V x) (W x))
      (t+(1+P*200)) := p.seq (exposedCode hp)

mirror_code WLMI.Design.Power.placeB
mirror_code WLMI.Design.Power.amplifyB
mirror_code WLMI.Design.Power.denseB
mirror_code WLMI.Design.Power.turnB
mirror_code WLMI.Design.Power.bookB
mirror_code WLMI.Design.Power.undoB
mirror_code WLMI.Design.Power.togetherB
mirror_code WLMI.Design.Power.exposedB

open Lean Elab Tactic Meta in
elab "productNode" : tactic => liftMetaTactic fun goal => do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Build do failure
  let args := ty.getAppArgs
  let f := args[args.size-2]!
  let .lam _ _ t _ := f.consumeMData | failure
  let t := t.consumeMData.headBeta.consumeMData
  let op := t.getAppFn.constName?.getD .anonymous
  let act (n : Lean.Name) := goal.applyConst n
  if op == ``place then act ``placeB
  else if op == ``amplify then act ``amplifyB
  else if op == ``dense then act ``denseB
  else if op == ``turn then act ``turnB
  else if op == ``turnBook then act ``bookB
  else if op == ``undo then act ``undoB
  else if op == ``togetherVec then act ``togetherB
  else if op == ``exposed then act ``exposedB
  else failure

macro "rectangular" : tactic => `(tactic|
  repeat' first
    | productNode
    | indexNode
    | scalarNode
    | exact atom .fst
    | exact atom .snd
    | exact atom .copy
    | exact atom .nzero
    | exact atom .oneNat
    | apply natural)

end Power
end WLMI.Design
