import WLMI.Generator.Basic.StageNumbers

/-! # Erasing transports between extensionally equal specifications -/
namespace WLMI.Setup
open Model
universe u v

theorem through {I : Type} (A : I → Sort u) (F : ∀ i, A i → Sort v)
    (P : ∀ a : ∀ i, A i, (∀ i, F i (a i)) → Prop)
    (a b : ∀ i, A i) (e : ∀ i, a i = b i)
    (x : ∀ i, F i (b i)) (hx : P b x) :
    P a (fun i => (congrArg (F i) (e i)).mpr (x i)) := by
  obtain rfl := funext e
  exact hx

theorem across {I : Type} (A : I → Sort u) (F : ∀ i, A i → Sort v)
    (P : ∀ a : ∀ i, A i, (∀ i, F i (a i)) → Prop)
    (a b : ∀ i, A i) (e : ∀ i, a i = b i)
    (x : ∀ i, F i (a i)) (hx : P a x) :
    P b (fun i => Eq.ndrec (motive := F i) (x i) (e i)) := by
  obtain rfl := funext e
  exact hx

theorem unAnd {a b : Prop} (f : a ∧ b → Sort u) (h : a ∧ b) (g : ∀ ha hb, f ⟨ha,hb⟩) :
    And.casesOn (motive := f) h g = g h.1 h.2 := by cases h; rfl

universe w
theorem unPair {a : Type u} {b : Type v} (f : a × b → Sort w)
    (h : a × b) (g : ∀ ha hb, f (ha,hb)) :
    Prod.casesOn (motive := f) h g = g h.1 h.2 := by cases h; rfl

theorem takeLeft {A : Sort u} (p : Prop) [Decidable p] (l : p → A) (r : ¬p → A) (h : p) :
    dite p l r = l h := dite_eq_left h

theorem takeBranch {A : Sort u} (p : Prop) [Decidable p] (l : p → A) (r : ¬p → A) (h : ¬p) :
    dite p l r = r h := dite_eq_right h

theorem unapply {I : Type} {A : I → Sort u} {x y : ∀ i, A i} (P : (∀ i, A i) → Prop)
    (h : ∀ i, x i = y i) (hy : P y) : P x := (funext h).symm ▸ hy

variable {K X Y : Type} [Field K] [DecidableEq K]
  {f g : X → Y}

theorem castBuild {a b : ℕ} (e : Build K f a = Build K g b) (h : f = g) (l : a = b)
    (p : Build K g b) : Twin.tree p.program = Twin.tree (e.mpr p).program := by
  subst f a; rfl

theorem castMeter {a b : X → ℕ} (e : Meter K f a = Meter K g b) (h : f = g) (l : a = b)
    (p : Meter K g b) : Twin.tree p.program = Twin.tree (e.mpr p).program := by
  subst f a; rfl

end WLMI.Setup

namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

partial def reveal (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  let x := head e
  let n := cname x
  if fuel == 0 || n == ``congrArg || n == .anonymous || n.getString! == "congr_simp" then return x
  let some v := (← getConstInfo n).value? true | return x
  let _ := v
  reveal (← expand x) (fuel-1)

def transport (ρ : Env) (n : Name) (A F a b e x p : Expr) : MetaM Expr := do
  let P ← withLocalDeclD `arg (← ρ.localType A) fun v => do
    let ty := mkApp F (mkApp v ρ.idx)
    withLocalDeclD `value (← ρ.localType ty) fun u =>
      do mkLambdaFVars #[v,u] (← claim ρ (mkApp u ρ.idx))
  return ← mkAppM n #[← ρ.fn A,← ρ.fn F,P,← ρ.fn a,← ρ.fn b,← ρ.fn e,← ρ.fn x,p]

def move (ρ : Env) (args : Array Expr) (p : Expr) : MetaM Expr := do
  if ← withReducible (isDefEq args[0]! args[1]!) then return p
  let h ← reveal args[2]!
  let a := h.getAppArgs
  if h.isAppOf ``congrArg then
    return ← transport ρ ``through a[0]! a[4]! a[2]! a[3]! a[5]! args[3]! p
  let n := cname h
  if n == `WLMI.Model.Build.congr_simp || n == `WLMI.Model.Meter.congr_simp then
    let name := if n.getPrefix == ``Build then ``castBuild else ``castMeter
    let pf ← mkAppM name #[args[2]!,a[8]!,a[11]!,args[3]!]
    let target ← claim ρ (mkApp4 (mkConst ``Eq.mpr [← getLevel args[0]!])
      args[0]! args[1]! args[2]! args[3]!)
    return ← mkAppOptM ``Makes.change #[some (mkConst ``SortTag.tree),some ρ.zone,none,some target.appArg!,some p,some (← ρ.fn pf)]
  throwError "unsupported transport {n} at {h}"

end WLMI.Setup.Derive
