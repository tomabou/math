import WLMI.Pairs.Repair
import WLMI.Pairs.LeadingResponse

/-!
# Cost rules for color-indexed tables

A table on pairs is filled with two scalar computations per pair. A read
dereferences the pair before selecting its color. No table operation here
compares or arithmetically combines two vectors in a single step.
-/
noncomputable section
namespace WLMI.Model.Build
open WLMI.Flag
variable {K X Y : Type} [Field K] [DecidableEq K] {n a b : ℕ}

def rt {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x * g x) (a+b+1+2) := (p.pair q).seq (atom .rtimes)
def rd {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x / g x) (a+(b+2)+1+2) :=
  (rt p (q.seq (atom .rinv))).equal fun _ => (div_eq_mul_inv ..).symm
def rn {f : X → ℝ} (p : Build K f a) :
    Build K (fun x => -f x) (2+a+1+2) :=
  (rsub (atom .zero) p).equal fun _ => zero_sub _
def rlt {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x < g x)) (a+b+1+2) := (p.pair q).seq (atom .lt)
def bn {f : X → Bool} (p : Build K f a) :
    Build K (fun x => ! f x) (a+1+max 2 2) :=
  (branch p (atom .no) (atom .yes)).equal fun x => by cases f x <;> rfl
def bandB {f g : X → Bool} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x && g x) (a+1+max b 2) :=
  (branch p q (atom .no)).equal fun x => by cases f x <;> rfl
def borB {f g : X → Bool} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x || g x) (a+1+max 2 b) :=
  (branch p (atom .yes) q).equal fun x => by cases f x <;> rfl
def beqB {f g : X → Bool} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x = g x)) (a+1+max b (b+1+max 2 2)) :=
  (branch p q q.bn).equal fun x => by cases f x <;> cases g x <;> rfl
def rabs {f : X → ℝ} (p : Build K f a) :
    Build K (fun x => |f x|) (2+a+1+2+1+max a (2+a+1+2)) :=
  (Build.cond (rle (atom .zero) p) p p.rn).equal fun x => by
    split
    · exact (abs_of_nonneg (by assumption)).symm
    · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

def atColor {f : X → Color (Fin n) → Y} {g : X → Color (Fin n)}
    (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x (g x)) (a+b+1+30) := by
  let h : Build K (fun x : (Color (Fin n) → Y) × Color (Fin n) =>
      if x.2.2 then x.1 (x.2.1,true) else x.1 (x.2.1,false)) 30 := by
    let e := Build.read (K:=K) ((atom (.fst (X:=Color (Fin n) → Y) (Y:=Color (Fin n)))).seq
      (atom .entries)) (atom .snd).proj₁
    exact (branch (atom .snd).proj₂ e.proj₂ e.proj₁).limit (by decide)
  exact ((p.pair q).seq h).equal fun x => by dsimp only; cases g x with
    | mk i v => cases v <;> rfl

def colorTable {f : X → Color (Fin n) → Y}
    (p : Build K (fun z : X × Color (Fin n) => f z.1 z.2) a) :
    Build K f (1+n*((8+a)+(8+a)+1+3)+2) := by
  let e₀ : Build K (fun x : X × Fin n => (x.1,x.2,false)) 8 :=
    pair (atom .fst) (pair (atom .snd) (atom .no))
  let e₁ : Build K (fun x : X × Fin n => (x.1,x.2,true)) 8 :=
    pair (atom .fst) (pair (atom .snd) (atom .yes))
  apply ((table (f:=fun x i => (f x (i,false),f x (i,true))) ((e₀.seq p).pair (e₁.seq p))).seq (atom .colors)).equal
  rintro x
  funext e
  obtain ⟨i,b⟩ := e
  cases b <;> rfl

def colorTag : Build K (@tag n) 30 := by
  apply Build.limit
  · apply (branch (atom .snd)
      ((atom .fst).seq (atom .back)) ((atom .fst).seq (atom .front))).equal
    rintro ⟨i,c⟩; cases c <;> rfl
  · decide

def colorUntag : Build K (@untag n) 30 := by
  apply Build.limit
  · apply (casesS (K:=K) (p:=fun i : Fin (n+n) => finSumFinEquiv.symm i)
      (f:=fun _ i => (i,false)) (g:=fun _ i => (i,true))
      (atom .separate) (pair (atom .snd) (atom .no)) (pair (atom .snd) (atom .yes))).equal
    intro i; unfold untag; cases finSumFinEquiv.symm i <;> rfl
  · decide

def tagC {f : X → Color (Fin n)} (p : Build K f a) :
    Build K (fun x => tag (f x)) (a+30) := p.seq colorTag
def untagC {f : X → Fin (n+n)} (p : Build K f a) :
    Build K (fun x => untag (f x)) (a+30) := p.seq colorUntag

def locateC {f : X → Lab n a} {g : X → Fin a} {c : ℕ}
    (p : Build K f b) (q : Build K g c) :
    Build K (fun x => locate (f x) (g x)) (b+c+1+(15+n*300)) :=
  (p.pair q).seq locator

open Lean Elab Tactic Meta in
elab "chromNode" : tactic => liftMetaTactic fun goal => do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Build do failure
  let args := ty.getAppArgs
  let f := args[args.size-2]!
  let .lam _ _ t _ := f.consumeMData | failure
  let t := t.consumeMData.headBeta.consumeMData
  if t.isBVar then failure
  let op := t.getAppFn.constName?.getD .anonymous
  let act (n : Name) := goal.applyConst n
  if op == ``HMul.hMul then act ``rt
  else if op == ``HDiv.hDiv then act ``rd
  else if op == ``Neg.neg then act ``rn
  else if op == ``abs then act ``rabs
  else if op == ``Bool.not then act ``bn
  else if op == ``and then act ``bandB
  else if op == ``or then act ``borB
  else if op == ``tag then act ``tagC
  else if op == ``untag then act ``untagC
  else if op == ``locate then act ``locateC
  else if op == ``Decidable.decide then
    act ``rlt <|> act ``realEq <|> act ``beqB <|> act ``natLE
  else failure

macro "chrom" : tactic => `(tactic|
  repeat' first
    | chromNode
    | scalarNode
    | exact atom .fst
    | exact atom .snd
    | exact atom .copy
    | exact atom .nil
    | exact atom .zero
    | exact atom .nzero
    | exact atom .oneNat
    | exact atom .one
    | exact atom .kzero
    | exact atom .kone
    | exact atom .yes
    | exact atom .no
    | exact key0
    | apply read
    | apply atColor)

end WLMI.Model.Build
