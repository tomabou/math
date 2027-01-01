import WLMI.Language.Skeleton
import WLMI.Language.Meter

/-! # Kernel-checked proofs that two instantiations have the same syntax

This elaborator traverses the definitions of program builders. It keeps
static parameters shared, duplicates abstract types and program values,
and synthesizes a proof using the inductive rules in `Twin`. Specifications
are ignored by the traversal, not by the type checker.
-/

namespace WLMI.Twin.Derive
open Lean Meta Elab Command Model

structure Env where
  xs : Array Expr := #[]
  ys : Array Expr := #[]
  hs : Array (Option Expr) := #[]
  ih : Option (Expr × Expr) := none

def Env.swap (ρ : Env) (e : Expr) :=
  e.replace fun x => if x.isFVar then (ρ.xs.idxOf? x).map fun i => ρ.ys[i]! else none

def Env.hyp? (ρ : Env) (e : Expr) : Option Expr := do
  if let some (term,pr) := ρ.ih then
    if term == e then return pr
  let i ← ρ.xs.idxOf? e
  ρ.hs[i]!

def Env.push (ρ : Env) (x y : Expr) (h : Option Expr) : Env :=
  ⟨ρ.xs.push x,ρ.ys.push y,ρ.hs.push h, ρ.ih⟩

register_option twin.expand : String := {
  defValue := ""
  descr := "Open the named definition after instantiating its arguments when deriving paired code."
}

def relName (n : Name) := `WLMI.Twin.Records ++ n
def proofName (n : Name) := `WLMI.Twin.Proofs ++ n

def paired (ρ : Env) (x : Expr) := #[x,ρ.swap x]
def constApp (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def expName (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

def simpleHead (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isAppOf ``LV.Jet.Space then return e
  whnf e

def descrip (t : Expr) : MetaM Expr := do
  if t.isType then return t
  let a ← whnf t
  return a

def relevant (t : Expr) : MetaM Bool := do
  let t ← descrip t
  if t.isType then return true
  if t.isForall then
    return ← forallTelescope t fun _ b => do
      let b ← whnf b
      return [``Build,``Meter,``Cmd,``Atom,``LV.Program,``LV.Jet,``LV.Source].contains (expName b)
        || (← getEnv).contains (relName (expName b))
  return [``Build,``Meter,``Cmd,``Atom,``LV.Program,``LV.Jet,``LV.Source].contains (expName t)
    || (← getEnv).contains (relName (expName t))

/-- A tag for a binder in a generated proof. The prefix is used to
instantiate the theorem at applications of the corresponding definition. -/
def tag (n : Name) (s : String) : Name := .mkSimple (s ++ n.eraseMacroScopes.toString)

def marker (n : Name) :=
  if n.toString.startsWith "parallel_" then 1
  else if n.toString.startsWith "evidence_" then 2
  else 0

def patternOf (ty : Expr) (count : Nat) : MetaM (Array Nat) := do
  let mut ar := #[]
  let mut t := ty
  for i in [0:count] do
    unless t.isForall do throwError "extra arguments at {i} while pairing {ty}"
    let mut k := 1
    t := t.bindingBody!
    if t.isForall && marker t.bindingName! == 1 then
      k := 2
      t := t.bindingBody!
      if t.isForall && marker t.bindingName! == 2 then
        k := 3
        t := t.bindingBody!
    ar := ar.push k
  return ar

def primitive (n : Name) (t : Expr) : Option (Name × Array Nat) := do
  let toName ← if n.getPrefix == ``Atom then some ``Atomic
    else if n.getPrefix == ``Cmd then some ``Program
    else if n.getPrefix == ``LV.Source then some ``Tapes
    else none
  let mut ar := #[]
  let mut t := t
  while t.isForall do
    let a := t.bindingDomain!
    let b := expName a
    let k := if a.isType || [``Atom,``Cmd,``LV.Source].contains b then 3
      else if b == ``Nat || b == ``Fin then 1 else 2
    ar := ar.push k
    t := t.bindingBody!
  return (n.updatePrefix toName, ar)

def triple (ρ : Env) (x h : Expr) := (paired ρ x).push h

theorem bothDite {A B : Type 1} (R : A → B → Prop) (p : Prop) [Decidable p]
    (a : p → A) (b : p → B) (c : ¬p → A) (d : ¬p → B)
    (ha : ∀ h, R (a h) (b h)) (hb : ∀ h, R (c h) (d h)) :
    R (dite p a c) (dite p b d) := by
  split
  · exact ha _
  · exact hb _

theorem moveEq {A : Type} {F G : A → Type 1}
    (R : ∀ i, F i → G i → Prop) {i j : A} (e : i = j) {x : F i} {y : G i}
    (h : R i x y) :
    R j (Eq.ndrec (motive:=F) x e) (Eq.ndrec (motive:=G) y e) := by
  cases e
  exact h

theorem moveStatic {A : Type} {F G : A → Type 1}
    (R : ∀ i, F i → G i → Prop) {i j : A} (e : i = j) {x : F j} {y : G j}
    (h : R j x y) :
    R i ((congrArg F e).mpr x) ((congrArg G e).mpr y) := by
  cases e
  exact h

theorem moveBuild {K L X X' Y Y' : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {S : Link K L} {I : Link X X'} {J : Link Y Y'}
    {f₀ f : X → Y} {g₀ g : X' → Y'} {a₀ a : ℕ} {b₀ b : ℕ}
    (x : Build K f₀ a₀ = Build K f a) (y : Build L g₀ b₀ = Build L g b)
    (hf : f₀ = f) (hg : g₀ = g) (ha : a₀ = a) (hb : b₀ = b)
    (p : Build K f a) (q : Build L g b)
    (h : Program S I J p.program q.program) :
    Program S I J (x.mpr p).program (y.mpr q).program := by
  subst f₀ g₀ a₀ b₀
  exact h

theorem moveMeter {K L X X' Y Y' : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {S : Link K L} {I : Link X X'} {J : Link Y Y'}
    {f₀ f : X → Y} {g₀ g : X' → Y'} {a₀ a : X → ℕ} {b₀ b : X' → ℕ}
    (x : Meter K f₀ a₀ = Meter K f a) (y : Meter L g₀ b₀ = Meter L g b)
    (hf : f₀ = f) (hg : g₀ = g) (ha : a₀ = a) (hb : b₀ = b)
    (p : Meter K f a) (q : Meter L g b)
    (h : Program S I J p.program q.program) :
    Program S I J (x.mpr p).program (y.mpr q).program := by
  subst f₀ g₀ a₀ b₀
  exact h

partial def reveal (e : Expr) (fuel : Nat := 6) : MetaM Expr := do
  let e := e.consumeMData.headBeta.consumeMData
  if fuel == 0 then return e
  if e.isLet then return ← reveal (e.letBody!.instantiate1 e.letValue!) (fuel-1)
  if e.isAppOf ``id then return ← reveal e.appArg! (fuel-1)
  let f := e.getAppFn
  if !f.isConst || f.constName! == ``congrArg || f.constName!.getString! == "congr_simp" then
    return e
  let c ← getConstInfo f.constName!
  if let some v := c.value? true then
    return ← reveal ((v.instantiateLevelParams c.levelParams f.constLevels!).beta e.getAppArgs) (fuel-1)
  return e

mutual

partial def applyPattern (ρ : Env) (args : Array Expr) (pat : Array Nat) : MetaM (Array Expr) := do
  if args.size != pat.size then throwError "pattern size {pat.size} versus {args.size}"
  let mut zs := #[]
  for x in args, v in pat do
    zs := zs.push x
    if v ≥ 2 then zs := zs.push (ρ.swap x)
    if v ≥ 3 then zs := zs.push (← witness ρ x)
  return zs

partial def fields (ρ : Env) (e : Expr) (name : Name) : MetaM Expr := do
  let args := e.getAppArgs
  let c ← getConstInfo name
  let pat ← patternOf c.type args.size
  return constApp name (← applyPattern ρ args pat)

/-- Logical relation for a type used as an input or output. -/
partial def link (ρ : Env) (x : Expr) : MetaM Expr := do
  let x := x.consumeMData
  if let some h := ρ.hyp? x then return h
  if (← getEnv).contains (proofName (expName x)) then
    return ← fields ρ x (proofName (expName x))
  let x ← simpleHead x
  if let .proj n i obj := x then
    let ty ← whnf (← inferType obj)
    let pr ← mkProjFn (getStructureCtor (← getEnv) n) [] ty.getAppArgs i obj
    let name := proofName (n ++ (getStructureFields (← getEnv) n)[i]!)
    if (← getEnv).contains name then return ← fields ρ pr name
    if n == ``LV.Jet then return ← mkAppM ``Joint.rel #[← witness ρ obj]
  if let some h := ρ.hyp? x then return h
  let args := x.getAppArgs
  let n := expName x
  if x.isForall && !x.bindingBody!.hasLooseBVars then
    let c := x.bindingBody!
    let i ← synthInstance (mkApp (mkConst ``Cells) x.bindingDomain!)
    return constApp ``vec ((paired ρ c) ++ #[x.bindingDomain!, i, ← link ρ c])
  if n == ``Prod || n == ``Sum then
    let a := args[0]!
    let b := args[1]!
    return constApp (if n == ``Prod then ``pair else ``sum)
      ((paired ρ a) ++ (paired ρ b) ++ #[← link ρ a,← link ρ b])
  if n == ``List || n == ``Option then
    let a := args[0]!
    return constApp (if n == ``List then ``stack else ``opt) (triple ρ a (← link ρ a))
  if n == ``LV.Jet.Space then
    return ← mkAppM ``Joint.rel #[← witness ρ x.appArg!]
  if (← getEnv).contains (proofName n) then
    return ← fields ρ x (proofName n)
  if x == ρ.swap x then return mkApp2 (mkConst ``same) x (← synthInstance (mkApp (mkConst ``Plain) x))
  throwError "could not synthesize a relation for data type {x}"

/-- Generate the relation on a pair of instantiated arguments. -/
partial def judgment (ρ : Env) (x : Expr) : MetaM Expr := do
  let y := ρ.swap x
  let t ← descrip (← inferType x)
  if t.isType then return mkApp2 (mkConst ``Link) x y
  if t.isForall then
    return ← forallTelescope t fun args _ => do
      zip ρ args fun σ zs => do
        mkForallFVars zs (← judgment σ (mkAppN x args))
  let n := expName t
  let a := t.getAppArgs
  if n == ``LV.Source then
    return constApp ``Tapes ((triple ρ a[0]! (← link ρ a[0]!)) ++ #[x,y])
  if n == ``LV.Jet || n == ``LV.Program then
    let b := if n == ``LV.Jet then 3 else 4
    let mut ty := #[]
    let mut clues := #[]
    for i in [0:b] do
      ty := ty ++ paired ρ a[i]!
      clues := clues.push (← link ρ a[i]!)
    return constApp (if n == ``LV.Jet then ``Joint else ``Plan)
      (ty ++ paired ρ a[b]! ++ paired ρ a[b+1]! ++ clues ++ #[x,y])
  if [``Build,``Meter,``Cmd,``Atom].contains n then
    let isB := n == ``Build || n == ``Meter
    let k := if isB then 2 else 0
    let u := if isB then 0 else 3
    let tx := a[u]!
    let ty := a[u+1]!
    let base := (triple ρ a[k]! (← link ρ a[k]!)) ++ paired ρ a[k+1]! ++ paired ρ a[k+2]!
      ++ paired ρ tx ++ paired ρ ty ++ #[← link ρ tx,← link ρ ty]
    if n == ``Atom then return constApp ``Atomic (base ++ paired ρ a[5]! ++ #[x,y])
    let p := if isB then constApp (if n == ``Build then ``Build.program else ``Meter.program)
        (a.push x) else x
    return constApp ``Program (base ++ paired ρ p)
  if (← getEnv).contains (relName n) then
    return mkApp2 (← fields ρ t (relName n)) x y
  throwError "unsupported program type {t}"

/-- Bind both copies in an interleaved telescope. -/
partial def zip (ρ : Env) (args : Array Expr) (k : Env → Array Expr → MetaM Expr)
    (i : Nat := 0) (zs : Array Expr := #[]) (allArgs : Bool := false) (others : List Name := []) : MetaM Expr := do
  if h : i < args.size then
    let x := args[i]
    let t ← inferType x
    let name := (← x.fvarId!.getDecl).userName
    let right := ρ.swap t
    let use ← relevant t
    if allArgs || others.contains name.eraseMacroScopes || use || t != right then
      return ← withLocalDecl (tag name "parallel_") (← x.fvarId!.getDecl).binderInfo right fun y => do
        let σ := ρ.push x y none
        let zs := (zs.push x).push y
        unless use do return ← zip σ args k (i+1) zs allArgs others
        let ht ← judgment σ x
        withLocalDeclD (tag name "evidence_") ht fun p =>
          zip (ρ.push x y p) args k (i+1) (zs.push p) allArgs others
    return ← zip ρ args k (i+1) (zs.push x) allArgs others
  k ρ zs

partial def recurseProof (ρ : Env) (e : Expr) (params : Nat) (cases : Nat) (induct : Bool) :
    MetaM Expr := do
  let n := expName e
  let as := e.getAppArgs
  let pos := if induct then params+1+cases else params+1
  let size := params+2+cases
  let t := as[pos]!
  let atExpr := fun j => mkAppN e.getAppFn ((as.extract 0 size).set! pos j)
  let mot ← withLocalDeclD `k (← inferType t) fun j => do
    mkLambdaFVars #[j] (← judgment ρ (atExpr j))
  let mut inputs := (as.extract 0 params).push mot
  if !induct then inputs := inputs.push t
  for j in [0:cases] do
    let z := as[params+(if induct then 1 else 2)+j]!
    let pr ← witness ρ z
    if induct && j == 1 then
      let step ← forallBoundedTelescope (← inferType z) (some (if n == ``List.rec then 2 else 1))
        fun args _ => do
          let prev := args.back!
          let v := atExpr prev
          withLocalDeclD `ih (mkApp mot prev) fun ih => do
            mkLambdaFVars (args.push ih) (mkAppN pr (args ++ #[v,ρ.swap v,ih]))
      inputs := inputs.push step
    else
      inputs := inputs.push pr
  if induct then inputs := inputs.push t
  let recPr := mkAppN (mkConst n (.zero :: e.getAppFn.constLevels!.drop 1)) inputs
  if as.size > size then
    let pat ← patternOf (mot.beta #[t]) (as.size-size)
    return mkAppN recPr (← applyPattern ρ (as.extract size as.size) pat)
  return recPr

partial def castProof (ρ : Env) (e : Expr) : MetaM Expr := do
  let a := e.getAppArgs
  let x := a[3]!
  let p ← witness ρ x
  let eq := a[2]!
  if ← isDefEq a[0]! a[1]! then return p
  let h ← reveal eq
  let b := h.getAppArgs
  if h.isAppOf ``congrArg && ρ.swap h.appArg! == h.appArg! then
    let f := b[4]!
    let r ← withLocalDeclD `i b[0]! fun i => do
      let t := mkApp f i
      withLocalDeclD `x t fun u => withLocalDeclD `y (ρ.swap t) fun v => do
        mkLambdaFVars #[i,u,v] (← judgment (ρ.push u v none) u)
    return constApp ``moveStatic #[b[0]!, f, ρ.swap f, r, b[2]!, b[3]!, h.appArg!, x, ρ.swap x, p]
  if h.isAppOf ``congrArg then
    let ty ← whnf a[0]!
    if ty.isAppOf ``Build || ty.isAppOf ``Meter then
      let ht ← mkEqRefl ty.appArg!
      return ← mkAppM (if ty.isAppOf ``Build then ``moveBuild else ``moveMeter)
        #[eq,ρ.swap eq,h.appArg!,ρ.swap h.appArg!,ht,ρ.swap ht,x,ρ.swap x,p]
  let n := expName h
  if n == `WLMI.Model.Build.congr_simp || n == `WLMI.Model.Meter.congr_simp then
    return ← mkAppM (if n.getPrefix == ``Build then ``moveBuild else ``moveMeter)
      #[eq,ρ.swap eq,b[8]!,ρ.swap b[8]!,b[11]!,ρ.swap b[11]!,x,ρ.swap x,p]
  throwError "unsupported transport {h} ({n})"

/-- Generate a proof by structural composition. -/
partial def witness (ρ : Env) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some h := ρ.hyp? e then return h
  if e.isLet then return ← witness ρ (e.letBody!.instantiate1 e.letValue!)
  if e.isLambda then
    return ← lambdaTelescope e fun args b => do
      zip ρ args fun σ zs => do
        mkLambdaFVars zs (← witness σ b)
  if e.isForall || (← inferType e).isType then return ← link ρ e
  let f := e.getAppFn
  let args := e.getAppArgs
  if f.isLambda || f.isLet || f.isMData then return ← witness ρ (e.headBeta.consumeMData)
  if let some hyp := ρ.hyp? f then
    let pat ← patternOf (← inferType hyp) args.size
    return mkAppN hyp (← applyPattern ρ args pat)
  let n := expName e
  if n == ``dite then
    let t := args[0]!
    let r ← withLocalDeclD `x t fun u => withLocalDeclD `y (ρ.swap t) fun v => do
      mkLambdaFVars #[u,v] (← judgment (ρ.push u v none) u)
    let l := args[3]!
    let a := args[4]!
    return constApp ``bothDite #[t,ρ.swap t,r,args[1]!,args[2]!,l,ρ.swap l,a,ρ.swap a,← witness ρ l,← witness ρ a]
  if n == ``Eq.ndrec then
    let f := args[2]!
    let r ← withLocalDeclD `i args[0]! fun i => do
      let t := mkApp f i
      withLocalDeclD `x t fun u => withLocalDeclD `y (ρ.swap t) fun v => do
        mkLambdaFVars #[i,u,v] (← judgment (ρ.push u v none) u)
    let p := args[3]!
    let h := constApp ``moveEq #[args[0]!, f, ρ.swap f,r,args[1]!,args[4]!,args[5]!,p,ρ.swap p,← witness ρ p]
    if args.size == 6 then return h
    let pat ← patternOf (r.beta #[args[4]!,e,ρ.swap e]) (args.size-6)
    return mkAppN h (← applyPattern ρ (args.extract 6 args.size) pat)
  if n == ``id then return ← witness ρ (mkAppN args[1]! (args.extract 2 args.size))
  if n == ``Eq.mpr then return ← castProof ρ e
  if n == ``Nat.recAux || n == ``Nat.rec then return ← recurseProof ρ e 0 2 true
  if n == ``List.rec then return ← recurseProof ρ e 1 2 true
  if n == ``Int.casesOn || n == ``Bool.casesOn || n == ``Nat.casesOn then
    return ← recurseProof ρ e 0 2 false
  if n == ``And.casesOn || n == ``Prod.casesOn then return ← recurseProof ρ e 2 1 false
  if n == ``Option.casesOn then return ← recurseProof ρ e 1 2 false
  if n == ``PProd.snd then
    let val ← whnf e.appArg!
    unless val.isAppOf ``PProd.mk do throwError "unexpected product {val}"
    return ← witness ρ val.appArg!
  if n == ``Build.mk || n == ``Meter.mk then return ← witness ρ args[7]!
  if n == ``Build.program || n == ``Meter.program then return ← witness ρ e.appArg!
  if n == ``LV.Jet.tape || n == ``LV.Jet.body then
    return ← mkAppM (if n == ``LV.Jet.tape then ``Joint.tape else ``Joint.body)
      #[← witness ρ e.appArg!]
  if n == ``LV.Jet.mk || n == ``LV.Program.mk then
    let a ← witness ρ args[6]!
    let b ← witness ρ args[7]!
    let h ← mkAppM ``And.intro #[a,b]
    if n == ``LV.Program.mk then return h
    let t ← unfoldDefinition? (← judgment ρ e)
    let some t := t | throwError "cannot open joint program"
    return mkApp3 (mkConst ``Exists.intro [2]) t.getAppArgs[0]! t.getAppArgs[1]!
      (← link ρ args[5]!) |>.app h
  if n == ``LV.Program.coins || n == ``LV.Program.code then
    return ← mkAppM (if n == ``LV.Program.coins then ``And.left else ``And.right)
      #[← witness ρ e.appArg!]
  if (← getEnv).contains (proofName n) then
    return ← fields ρ e (proofName n)
  if !n.isAnonymous then
    if let some (p,pat) := primitive n (← getConstInfo n).type then
      return constApp p (← applyPattern ρ args pat)
  if twin.expand.get (← getOptions) == n.toString then
    return ← witness ρ (← unfoldDefinition e)
  throwError "no paired implementation for {n} at {e.getAppFn}"

end

def lastRec (ρ : Env) (name : Name) (args : Array Expr) : MetaM Expr := do
  let some #[zero,succ] ← getEqnsFor? name | throwError "expected two equations for {name}"
  let k := args.back!
  let ps := args.pop
  let e := constApp name args
  let motive ← mkLambdaFVars #[k] (← judgment ρ e)
  let lhs := (← inferType (constApp zero ps)).appArg!
  let rhs := (← inferType (constApp succ args)).appArg!
  let base ← witness ρ lhs
  let step ← withLocalDeclD `ih (mkApp motive k) fun ih => do
    mkLambdaFVars #[k,ih] (← witness {ρ with ih:=some (e,ih)} rhs)
  return mkApp4 (mkConst ``Nat.rec [0]) motive base step k

def generate (name : Name) (inspect : Bool := false) (others : List Name := []) : MetaM Unit := do
  let c ← getConstInfo name
  let .defnInfo info := c | throwError "{name} has no body"
  unless info.levelParams.isEmpty do throwError "universe parameters of {name}"
  let packed ← forallTelescope info.type fun args _ => do
    zip (others:=others) {} args fun σ zs => do
      let e := mkAppN (mkConst name) args
      let t ← judgment σ e
      let ty ← mkForallFVars zs t
      if inspect then logInfo m!"{ty}"
      let body := info.value.beta args
      let pr ← if expName body == ``Nat.brecOn then lastRec σ name args else witness σ body
      let val ← mkLambdaFVars zs pr
      if inspect then
        logInfo m!"{pr}"
        check pr
        unless ← isDefEq (← inferType pr) t do
          throwError "produced {← inferType pr}, need {t}"
      return mkApp ty val
  addDecl (.thmDecl {name:=proofName name, levelParams:=[], type:=packed.appFn!, value:=packed.appArg!})

elab "mirror_code " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do generate name

elab "mirror_using " n:ident " [" args:ident,* "]" : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do generate name false (args.getElems.toList.map (·.getId))

elab "trace_mirror " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do generate name true

end WLMI.Twin.Derive
