import WLMI.Generator.Basic.StageTree

/-! # Kernel-checked uniform generation lemmas for the typed builders -/
namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

structure Args where
  params : Array Expr := #[]
  actual : Array Expr := #[]
  facts : Array Expr := #[]

def Args.push (as : Args) (p x : Expr) : Args :=
  {as with params := as.params.push p, actual := as.actual.push x}

def Args.fact (as : Args) (h : Expr) : Args := {as with facts := as.facts.push h}

partial def bind (ρ : Env) (as : Args) (t : Expr) (stat : List Name) (count : Nat)
    (go : Env → Args → MetaM Unit) : MetaM Unit := withIncRecDepth do
  if !t.isForall || count == 0 then return ← go ρ as
  let n := t.bindingName!
  let a := t.bindingDomain!
  let i := as.params.size
  if stat.contains n.eraseMacroScopes then
    unless ρ.fixed a do throwError "fixed argument {n} has a variable type {a}"
    return ← withLocalDeclD (fixedBinder n) a fun x =>
      bind ρ (as.push x x) (t.bindingBody!.instantiate1 x) stat (count-1) go
  withLocalDeclD n (← ρ.localType a) fun p => do
    let x := mkApp p ρ.idx
    let tail := t.bindingBody!.instantiate1 x
    let as := as.push p x
    if let some c ← claim? ρ x then
      return ← withLocalDeclD (need i) c fun h => do
        let ρ := ρ.push x h
        let as := as.fact h
        if c.isAppOf ``Ix && a.isConstOf ``Nat then
          return ← withLocalDeclD (cap i) (← ρ.fact ``Short x) fun b => do
            withLocalDeclD (budget i) (← ρ.fact ``Allows x) fun w =>
              bind ((ρ.pushShort x b).pushWide x w) ((as.fact b).fact w) tail stat (count-1) go
        bind ρ as tail stat (count-1) go
    bind ρ as tail stat (count-1) go

def Args.finish (as : Args) (ρ : Env) (n : Name) (t v : Expr) : MetaM Unit := do
  let hs := as.facts.filter (fun h => v.containsFVar h.fvarId!)
  let bs := #[ρ.zone] ++ as.params ++ hs
  let ty ← mkForallFVars bs t
  let val ← mkLambdaFVars bs v
  if ty.hasFVar || val.hasFVar then throwError "free variable resulting in {n}"
  addDecl (.thmDecl {name := proofOf n, levelParams := [], type := ty, value := val})

def derive (n : Name) (stat : List Name := []) : MetaM Unit := do
  let info ← getConstInfo n
  let some v := info.value? true | throwError "no body for {n}"
  withZone fun ρ => bind ρ {} info.type stat 1000 fun ρ as => do
    let t ← claim ρ (constApp n as.actual)
    let e := head (v.beta as.actual)
    let p ← witness ρ e
    as.finish ρ n t p

elab "stage_code " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do derive name

elab "stage_fixed " n:ident " [" fixed:ident,* "]" : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do derive name (fixed.getElems.toList.map (·.getId))

end WLMI.Setup.Derive
