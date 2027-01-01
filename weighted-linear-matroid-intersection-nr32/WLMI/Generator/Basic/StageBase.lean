import WLMI.Generator.SetupCode
import WLMI.Language.Meter

/-!
# A proof-producing elaborator for program generation

Each formal parameter may vary with the dimensions. Only those parameters
used in the erased program need generation witnesses. A size parameter
used only by its correctness proof carries no computational obligation.
-/
namespace WLMI.Setup
open Twin (Draw)

def Launch (C : Zone) (t : C → Draw) (p : C → Twin.Tree) :=
  Coins C t ∧ Emits C p

variable {C : Zone} {f g : C → ℕ}

theorem Short.sub (a : Short C f) (g : C → ℕ) : Short C (fun i => f i-g i) :=
  a.down fun _ => Nat.sub_le ..

theorem Short.div (a : Short C f) (g : C → ℕ) : Short C (fun i => f i/g i) :=
  a.down fun _ => Nat.div_le_self ..

theorem Allows.sub (a : Allows C f) (g : C → ℕ) : Allows C (fun i => f i-g i) :=
  a.down fun _ => Nat.sub_le ..

theorem Allows.div (a : Allows C f) (g : C → ℕ) : Allows C (fun i => f i/g i) :=
  a.down fun _ => Nat.div_le_self ..

theorem Allows.min (a : Allows C f) (g : C → ℕ) :
    Allows C (fun i => Min.min (f i) (g i)) := a.down (fun _ => min_le_left ..)

theorem Allows.max (a : Allows C f) (b : Allows C g) :
    Allows C (fun i => Max.max (f i) (g i)) :=
  (a.add b).down (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem Allows.left (a : Short C f) (b : Allows C g) : Allows C (fun i => f i*g i) :=
  (b.mul a).down fun _ => (mul_comm _ _).le

namespace Launch
variable {C : Zone} {t : C → Draw} {p : C → Twin.Tree}
theorem intro (a : Coins C t) (b : Emits C p) : Launch C t p := ⟨a,b⟩
theorem coins (h : Launch C t p) : Coins C t := h.1
theorem body (h : Launch C t p) : Emits C p := h.2
theorem pull {D : Zone} {j : D → C} (e : Launch C t p) (a : Pull C D j) :
    Launch D (fun i => t (j i)) (fun i => p (j i)) := ⟨e.1.pull a,e.2.pull a⟩
end Launch
end WLMI.Setup

namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

def proofOf (n : Name) := `WLMI.Setup.Proofs ++ n
def recordOf (n : Name) := `WLMI.Setup.Records ++ n

def cname (e : Expr) := e.getAppFn.constName?.getD .anonymous
def constApp (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def simple (e : Expr) : Expr := e.consumeMData.headBeta.consumeMData

partial def head (e : Expr) : Expr :=
  let e := simple e
  if e.isLet then head (e.letBody!.instantiate1 e.letValue!)
  else if e.isAppOf ``id then head e.appArg!
  else e

structure Env where
  zone : Expr
  idx : Expr
  xs : Array Expr := #[]
  hs : Array Expr := #[]
  ls : Array Expr := #[]
  ss : Array Expr := #[]
  delta : Array Name := #[]
  ws : Array Expr := #[]
  as : Array Expr := #[]

def Env.push (ρ : Env) (x h : Expr) : Env :=
  {ρ with xs := ρ.xs.push x,hs := ρ.hs.push h}

def Env.pushShort (ρ : Env) (x h : Expr) : Env :=
  {ρ with ls := ρ.ls.push x,ss := ρ.ss.push h}

def Env.pushWide (ρ : Env) (x h : Expr) : Env :=
  {ρ with ws := ρ.ws.push x,as := ρ.as.push h}

def Env.allow? (ρ : Env) (x : Expr) : Option Expr := do
  let i ← ρ.ws.idxOf? x
  return ρ.as[i]!

def Env.known? (ρ : Env) (x : Expr) : Option Expr := do
  let i ← ρ.xs.idxOf? x
  return ρ.hs[i]!

def Env.brief? (ρ : Env) (x : Expr) : Option Expr := do
  let i ← ρ.ls.idxOf? x
  return ρ.ss[i]!

def Env.fixed (ρ : Env) (x : Expr) := !x.containsFVar ρ.idx.fvarId!

def Env.fn (ρ : Env) (x : Expr) : MetaM Expr :=
  mkLambdaFVars #[ρ.idx] x (etaReduce:=true)

def Env.localType (ρ : Env) (x : Expr) : MetaM Expr := mkForallFVars #[ρ.idx] x

def Env.fact (ρ : Env) (n : Name) (x : Expr) : MetaM Expr := do
  return mkApp2 (mkConst n) ρ.zone (← ρ.fn x)

def Env.ix (ρ : Env) (x : Expr) := ρ.fact ``Ix x
def Env.emit (ρ : Env) (x : Expr) := ρ.fact ``Emits x
def Env.tape (ρ : Env) (x : Expr) := ρ.fact ``Coins x

def withZone {α : Type} (f : Env → MetaM α) : MetaM α :=
  withLocalDeclD `C (mkConst ``Zone) fun C =>
    withLocalDeclD `i (mkApp (mkConst ``Zone.ι) C) fun i => f {zone := C,idx := i}

def form (n : Name) (args : Array Expr) (x : Expr) := constApp n (args.push x)

def eraseCmd (x : Expr) : MetaM Expr := do
  let a ← whnf (← inferType x)
  return form ``Twin.tree a.getAppArgs x

def eraseSource (x : Expr) : MetaM Expr := do
  let a ← whnf (← inferType x)
  return form ``Twin.draw a.getAppArgs x

def observation? (ρ : Env) (x : Expr) (t : Expr) : MetaM (Option Expr) := do
  let n := cname t
  let ys := t.getAppArgs
  if n == ``Nat then return some (← ρ.ix x)
  if n == ``Fin then return some (← ρ.ix (form ``Fin.val ys x))
  if n == ``Cmd then return some (← ρ.emit (form ``Twin.tree ys x))
  if n == ``Atom then
    return some (← ρ.emit (mkApp (mkConst ``Twin.Tree.atom) (form ``Twin.instruction ys x)))
  if n == ``LV.Source then return some (← ρ.tape (form ``Twin.draw ys x))
  if n == ``Build || n == ``Meter then
    let c := if n == ``Build then ``Build.program else ``Meter.program
    return some (← ρ.emit (← eraseCmd (form c ys x)))
  if n == ``LV.Jet || n == ``LV.Program then
    let p := n == ``LV.Jet
    let t ← eraseSource (form (if p then ``LV.Jet.tape else ``LV.Program.coins) ys x)
    let u ← eraseCmd (form (if p then ``LV.Jet.body else ``LV.Program.code) ys x)
    return some (mkApp3 (mkConst ``Launch) ρ.zone (← ρ.fn t) (← ρ.fn u))
  if (← getEnv).contains (recordOf n) then
    return some (constApp (recordOf n) (#[ρ.zone] ++ (← (ys.push x).mapM ρ.fn)))
  return none

def need (i : Nat) := Name.num `genArg i
def budget (i : Nat) := Name.num `allowArg i
def cap (i : Nat) := Name.num `shortArg i

def functionResult (n : Name) : MetaM Bool := do
  return [``Cmd,``Atom,``LV.Source,``Build,``Meter,``LV.Jet,``LV.Program].contains n ||
    (← getEnv).contains (recordOf n)

partial def higher {α : Type} (ρ : Env) (x : Expr)
    (params facts : Array Expr) (go : Env → Expr → Array Expr → MetaM α) : MetaM α :=
  withIncRecDepth do
  let raw ← inferType x
  if (← getEnv).contains (recordOf (cname raw)) then return ← go ρ x (params ++ facts)
  let t ← whnf raw
  if !t.isForall then return ← go ρ x (params ++ facts)
  let a := t.bindingDomain!
  withLocalDeclD t.bindingName! (← ρ.localType a) fun p => do
    let y := mkApp p ρ.idx
    let z := mkApp x y
    if let some f ← observation? ρ y (← whnf a) then
      return ← withLocalDeclD (need params.size) f fun h =>
        higher (ρ.push y h) z (params.push p) (facts.push h) go
    higher ρ z (params.push p) facts go

def claim? (ρ : Env) (x : Expr) : MetaM (Option Expr) := do
  let t := head (← inferType x)
  if t.isSort || (← isProp t) then return none
  if (← getEnv).contains (recordOf (cname t)) then return ← observation? ρ x t
  let b ← whnf t
  if b.isForall then
    if !(← forallTelescope b fun _ v => do
      if ← functionResult (cname v) then return true
      functionResult (cname (← whnf v))) then return none
    return ← higher ρ x #[] #[] fun ρ y args => do
      let s ← inferType y
      let form ← if (← getEnv).contains (recordOf (cname s)) then pure s else whnf s
      if let some st ← observation? ρ y form then
        return some (← mkForallFVars args st)
      return none
  observation? ρ x b

def claim (ρ : Env) (x : Expr) : MetaM Expr := do
  if let some r ← claim? ρ x then return r
  throwError "no generation judgment for {← inferType x}"

end WLMI.Setup.Derive
