import WLMI.Fallback.Solver
import WLMI.Language.Meter

/-! # Compiling cell operations, the minimum scan, and a single pivot -/

noncomputable section
namespace WLMI.Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

/- A small proof search tactic for scalar expressions. Every result is
checked by the kernel against the composition rules. -/
open Lean Elab Tactic Meta in
elab "scalarNode" : tactic => liftMetaTactic fun goal => do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Build do failure
  let args := ty.getAppArgs
  let f := args[args.size-2]!
  let .lam _ _ t _ := f.consumeMData | failure
  let t := t.consumeMData.headBeta.consumeMData
  let op := t.getAppFn.constName?.getD .anonymous
  let act (n : Name) := goal.applyConst n
  if t.isBVar then failure
  else if op == ``Prod.fst then act ``proj₁
  else if op == ``Prod.snd then act ``proj₂
  else if op == ``Prod.mk then act ``pair
  else if op == ``Sum.inl then act ``left
  else if op == ``Sum.inr then act ``right
  else if op == ``Option.some then act ``some
  else if op == ``ite then act ``Build.cond
  else if op == ``price then act ``pricing
  else if op == ``bid then act ``bidding
  else if op == ``real then act ``realPart
  else if op == ``Option.getD then act ``getD
  else if op == ``Option.join then act ``join
  else if op == ``HAdd.hAdd then
    act ``keyPlus <|> act ``nadd <|> act ``radd <|> act ``kadd
  else if op == ``HSub.hSub then act ``keySub <|> act ``ksub <|> act ``rsub
  else if op == ``HMul.hMul then act ``kmul
  else if op == ``HDiv.hDiv then act ``kdiv
  else if op == ``Decidable.decide then
    act ``empty <|> act ``isLabel <|> act ``ntag <|> act ``isZero <|>
      act ``nEq <|> act ``keyCmp <|> act ``rle
  else if t.isApp && t.appArg!.hasLooseBVars then act ``read
  else failure

macro "scalar" : tactic => `(tactic|
  repeat' first
    | scalarNode
    | exact atom .fst
    | exact atom .snd
    | exact atom .copy
    | exact atom .nil
    | exact atom .zero
    | exact atom .nzero
    | exact atom .oneNat
    | exact key0
    | apply read)

def pivotEntry : Build K (fun z : Tab K r n × Fin r × Fin n × Fin r × Fin n =>
    pivot z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) 400 := by
  unfold pivot
  apply limit
  · scalar
  · decide

def bestOfTwo : Build K (fun z : Cand X × Cand X => better z.1 z.2) 100 := by
  let q : Build K (fun z : (Cand X × Cand X) × Key × X => better (Option.some z.2) z.1.2) 90 := by
    apply limit
    · apply equal (f := fun z => if z.1.2 = none then Option.some z.2 else
        (if z.2.1 ≤ (z.1.2.getD z.2).1 then Option.some z.2 else z.1.2))
      · scalar
      · rintro ⟨⟨x,y⟩,a⟩
        cases y <;> simp [better]
    · decide
  exact ((casesO (f := fun z : Cand X × Cand X => z.2) (p := Prod.fst)
      (g := fun z a => better (Option.some a) z.2) (atom .fst) (atom .snd) q).equal
        (g := fun z => better z.1 z.2) (by rintro ⟨x,y⟩; cases x <;> rfl)).limit (b := 100) (by decide)

def scanCode {f : X → Fin n → Cand Y}
    (p : Build K (fun z : X × Fin n => f z.1 z.2) a) :
    Build K (fun x => scan (f x)) (1+(2+n*(7+a+4+1+100+3))) := by
  unfold scan
  exact fold (g := fun x i acc => better (f x i) acc) (atom .nil)
    ((pair (((atom .fst).pair (atom .snd).proj₁).seq p) (atom .snd).proj₂).seq bestOfTwo)

def replicate {f : X → Y} (p : Build K f a) :
    Build K (fun x (_ : Fin n) => f x) (1+n*(2+a+3)) :=
  table (f := fun x _ => f x) ((atom .fst).seq p)

def changeCell : Build K (fun z : (Fin n → X) × Fin n × X =>
    Function.update z.1 z.2.1 z.2.2) (1+n*60) := by
  apply limit
  · apply table
    simp only [Function.update_apply]
    scalar
  · gcongr; decide

def pivotCode : Build K (fun z : Tab K r n × Fin r × Fin n => pivot z.1 z.2.1 z.2.2)
    (1+r*(4+n*500)) := by
  apply limit
  · apply table
    apply table
    apply Build.seq (f := fun z : ((Tab K r n × Fin r × Fin n) × Fin r) × Fin n =>
      (z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2,z.2)) (q := pivotEntry)
    scalar
  · ring_nf; gcongr; decide

end WLMI.Model.Build
