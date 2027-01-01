import WLMI.Generator.Basic.StageMove

/-! # Generating each primitive instruction and composing generated programs -/
namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

def asStatic (n : Name) := n.toString.startsWith "static_"
def fixedBinder (n : Name) := Name.mkSimple ("static_" ++ n.eraseMacroScopes.toString)

def premise? (n : Name) : Option (Name × Nat) := do
  match n with
  | .num p k => if p == `shortArg || p == `genArg || p == `allowArg then some (p,k) else none
  | .str _ s =>
    if s.startsWith "gen_" then return (`genArg,← (s.drop 4).toString.toNat?)
    if s.startsWith "allow_" then return (`allowArg,← (s.drop 6).toString.toNat?)
    if s.startsWith "short_" then return (`shortArg,← (s.drop 6).toString.toNat?)
    none
  | _ => none

mutual

partial def nat (ρ : Env) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := head x
  if ρ.fixed x then return mkApp2 (mkConst ``Ix.const) ρ.zone x
  if let some p ← ρ.knownEq? x then return p
  if let some v ← project? x then return ← nat ρ v
  let n := cname x
  if (← getEnv).contains (proofOf n) then return ← application ρ (proofOf n) x.getAppArgs
  if let some op := appNum n then
    return ← mkAppM op #[← nat ρ x.appFn!.appArg!, ← nat ρ x.appArg!]
  if isPow n then
    let a ← nat ρ x.appFn!.appArg!
    let b := x.appArg!
    if ρ.fixed b then return ← mkAppM ``Ix.power #[a,b]
    return ← mkAppM ``Ix.pow #[a,← nat ρ b,← short ρ b]
  if n == ``Nat.succ then return ← mkAppM ``Ix.succ #[← nat ρ x.appArg!]
  if n == ``Nat.sqrt then return ← mkAppM ``Ix.sqrt #[← nat ρ x.appArg!]
  if n == ``Fin.val then return ← fin ρ x.appArg!
  if n == ``ite then
    let a := x.getAppArgs
    return ← mkAppM ``Ix.cond #[← test ρ a[1]!,← nat ρ a[3]!,← nat ρ a[4]!]
  if x.getAppFn.isConst then return ← nat ρ (← guarded x)
  throwError "cannot build scalar {x}"

partial def short (ρ : Env) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := head x
  if ρ.fixed x then return mkApp2 (mkConst ``Short.const) ρ.zone x
  if let some p := ρ.brief? x then return p
  for y in ρ.ls, p in ρ.ss do
    if x.getAppFn == y.getAppFn && (← isDefEq x y) then return p
  if let some v ← project? x then return ← short ρ v
  let n := cname x
  if (← getEnv).contains (proofOf (n ++ `bounded)) then
    return ← application ρ (proofOf (n ++ `bounded)) x.getAppArgs
  if n == ``Nat.clog then
    let h ← mkAppM ``Ix.bits #[← nat ρ x.appArg!]
    return ← mkAppM ``Bits.clog #[h, ← ρ.fn x.appFn!.appArg!]
  if let some p := appNum n then
    if p == ``Ix.sub || p == ``Ix.div then
      return ← mkAppM (if p == ``Ix.sub then ``Short.sub else ``Short.div)
        #[← short ρ x.appFn!.appArg!,← ρ.fn x.appArg!]
    if p == ``Ix.add || p == ``Ix.mul then
      return ← mkAppM (if p == ``Ix.add then ``Short.add else ``Short.mul)
        #[← short ρ x.appFn!.appArg!,← short ρ x.appArg!]
  if isPow n && ρ.fixed x.appArg! then
    return ← mkAppM ``Short.pow #[← short ρ x.appFn!.appArg!,x.appArg!]
  if x.getAppFn.isConst then return ← short ρ (← guarded x)
  throwError "cannot bound loop count {x} by a polynomial in the scale"

partial def wide (ρ : Env) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := head x
  if ρ.fixed x then return mkApp2 (mkConst ``Allows.const) ρ.zone x
  if let some p := ρ.allow? x then return p
  for y in ρ.ws, p in ρ.as do
    if x.getAppFn == y.getAppFn && (← isDefEq x y) then return p
  let n := cname x
  if let some p := appNum n then
    let a := x.appFn!.appArg!
    let b := x.appArg!
    if p == ``Ix.sub || p == ``Ix.div then
      return ← mkAppM (if p == ``Ix.sub then ``Allows.sub else ``Allows.div)
        #[← wide ρ a,← ρ.fn b]
    if p == ``Ix.min then return ← mkAppM ``Allows.min #[← wide ρ a,← ρ.fn b]
    if p == ``Ix.max then return ← mkAppM ``Allows.max #[← wide ρ a,← wide ρ b]
    if p == ``Ix.add then return ← mkAppM ``Allows.add #[← wide ρ a,← wide ρ b]
    if p == ``Ix.mul then
      if ρ.fixed a then return ← mkAppM ``Allows.left #[← short ρ a,← wide ρ b]
      return ← mkAppM ``Allows.mul #[← wide ρ a,← short ρ b]
  if n == ``Nat.clog || n == ``HPow.hPow then
    return ← mkAppM ``Short.allows #[← short ρ x]
  if x.getAppFn.isConst then return ← wide ρ (← guarded x)
  return ← mkAppM ``Short.allows #[← short ρ x]

partial def fin (ρ : Env) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := head x
  if let some p ← ρ.knownEq? x then return p
  if ρ.fixed x then
    return mkApp2 (mkConst ``Ix.const) ρ.zone (← mkAppM ``Fin.val #[x])
  if let some v ← project? x then return ← fin ρ v
  let n := cname x
  if (← getEnv).contains (proofOf n) then return ← application ρ (proofOf n) x.getAppArgs
  if n == ``Fin.mk then return ← nat ρ x.appFn!.appArg!
  if n == ``Fin.succ then return ← mkAppM ``Ix.succ #[← fin ρ x.appArg!]
  if n == ``Fin.castLE || n == ``Fin.cast || n == ``Fin.castSucc || n == ``Fin.castAdd then
    return ← fin ρ x.appArg!
  if x.getAppFn.isConst then return ← fin ρ (← guarded x)
  throwError "cannot build bounded index {x}"

partial def test (ρ : Env) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := head x
  if let some v ← project? x then return ← test ρ v
  let n := cname x
  if [``LE.le,``LT.lt,``Eq,``Nat.le,``Nat.lt].contains n then
    let op := if n == ``Eq then ``Ix.eq else if n == ``LT.lt || n == ``Nat.lt then ``Ix.lt else ``Ix.le
    return ← mkAppM op #[← nat ρ x.appFn!.appArg!,← nat ρ x.appArg!]
  if n == ``Not then return ← mkAppM ``Test.neg #[← test ρ x.appArg!]
  if n == ``And || n == ``Or then
    return ← mkAppM (if n == ``And then ``Test.and else ``Test.or)
      #[← test ρ x.appFn!.appArg!,← test ρ x.appArg!]
  if x.getAppFn.isConst then return ← test ρ (← guarded x)
  throwError "cannot build static test {x}"

partial def atomProof (ρ : Env) (e : Expr) : MetaM Expr := do
  let n := cname e
  let xs := e.getAppArgs
  if [``Atom.read,``Atom.colors,``Atom.entries,``Atom.len,``Atom.feq,``Atom.fle,``Atom.val,
      ``Atom.inside].contains n then
    return ← mkAppM (n.updatePrefix ``Emits) #[← nat ρ xs[3]!]
  if [``Atom.front,``Atom.back,``Atom.separate,``Atom.combine,``Atom.quotient,``Atom.rem].contains n then
    return ← mkAppM (n.updatePrefix ``Emits) #[← nat ρ xs[3]!,← nat ρ xs[4]!]
  if n == ``Atom.index then
    return ← mkAppM ``Emits.index #[← nat ρ xs[3]!,← fin ρ xs.back!]
  let tag := n.updatePrefix ``Twin.Instruction
  unless (← getEnv).contains tag do throwError "unexpected instruction {e}"
  return mkApp2 (mkConst ``Emits.leaf) ρ.zone (mkConst tag)

partial def application (ρ : Env) (name : Name) (args : Array Expr) : MetaM Expr := withIncRecDepth do
  let c ← getConstInfo name
  useProof ρ name (mkApp (mkConst name) ρ.zone) c.type.bindingBody! args

partial def moreProof (ρ : Env) (p : Expr) (args : Array Expr) : MetaM Expr := do
  if args.isEmpty then return p
  useProof ρ (cname p) p (head (← inferType p)) args

partial def useProof (ρ : Env) (name : Name) (p body : Expr) (args : Array Expr) :
    MetaM Expr := withIncRecDepth do
  let mut t := body
  let mut z := p
  let mut args := args
  let mut i := 0
  let mut facts := false
  while t.isForall do
    if let some (p,k) := premise? t.bindingName! then
      facts := true
      if k ≥ args.size then throwError "no argument {k} in {name}"
      let a := args[k]!
      if p == `allowArg then z := mkApp z (← wide ρ a)
      else if p == `shortArg then z := mkApp z (← short ρ a)
      else if p == `genArg then z := mkApp z (← witness ρ a)
      else throwError "unknown premise {p} in {name}"
      t := t.bindingBody!
      continue
    if facts then
      facts := false
      args := args.extract i args.size
      i := 0
    if i ≥ args.size then throwError "missing parameter {t.bindingName!} in {name}"
    let a := args[i]!
    i := i+1
    if !t.isForall then throwError "extra parameter while applying {name} at {a}"
    if asStatic t.bindingName! then
      unless ρ.fixed a do throwError "expected a fixed argument in {name}, got {a}"
      z := mkApp z a
    else
      z := mkApp z (← ρ.fn a)
    t := t.bindingBody!
  if i < args.size then throwError "too many arguments in {name}"
  return z

partial def align (ρ : Env) (u v eq : Expr) (as : Array Expr) : MetaM Expr := withIncRecDepth do
    let ty ← inferType u
    let pred ← withLocalDeclD `z (← ρ.localType ty) fun z => do
      mkLambdaFVars #[z] (← claim ρ (mkApp z ρ.idx))
    let p ← mkAppOptM ``unapply #[some (mkApp (mkConst ``Zone.ι) ρ.zone),
      some (← ρ.fn ty),some (← ρ.fn u),some (← ρ.fn v),some pred,some (← ρ.fn eq),some (← witness ρ v)]
    return ← moreProof ρ p as

partial def witness (ρ : Env) (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := head e
  if let some h ← ρ.knownEq? e then return h
  for y in ρ.xs, p in ρ.hs do
    if y.getAppFn == e.getAppFn && e.getAppNumArgs > y.getAppNumArgs then
      let xs := e.getAppArgs
      if mkAppN e.getAppFn (xs.extract 0 y.getAppNumArgs) == y then
        return ← moreProof ρ p (xs.extract y.getAppNumArgs xs.size)
  let raw ← inferType e
  let ty ← whnf raw
  if ty.isForall && !(← getEnv).contains (recordOf (cname raw)) then
    return ← higher ρ e #[] #[] fun ρ u args => do
      mkLambdaFVars args (← witness ρ u)
  let n := cname e
  if ρ.delta.contains n then return ← witness ρ (← guarded e)
  if (← getEnv).contains (proofOf n) then
    return ← application ρ (proofOf n) e.getAppArgs
  let xs := e.getAppArgs
  if let some v ← project? e then return ← witness ρ v
  -- A realizer retains its implementation. Its generation judgment
  -- concerns the program instantiated in a fixed reference world.
  if n == `WLMI.Flag.Tiers.CanBegin.mk then
    return ← witness ρ xs[9]!
  if n == `WLMI.Realizer.mk then
    return ← witness ρ (mkApp xs[3]! (mkConst `WLMI.Setup.reference))
  if n == `WLMI.Realizer.program && xs.size == 5 then
    return ← witness ρ xs[3]!
  if n == ``PProd.snd then
    let b ← whnf e.appArg!
    if b.isAppOf ``PProd.mk then return ← witness ρ b.appArg!
  if n == ``Nat.recAux || n == ``Nat.rec then
    for y in ρ.xs, h in ρ.hs do
      if (cname y != .anonymous || y.getAppNumArgs > 1) && (← isDefEq e y) then return h
    let a := head xs[3]!
    if ← withReducible (isDefEq a (mkNatLit 0)) then
      return ← witness ρ (mkAppN xs[1]! (xs.extract 4 xs.size))
    let aw ← whnf a
    if aw.isAppOf ``Nat.succ then
      let k := aw.appArg!
      let recAt := mkApp4 e.getAppFn xs[0]! xs[1]! xs[2]! k
      return ← witness ρ (mkAppN (mkApp2 xs[2]! k recAt) (xs.extract 4 xs.size))
    throwError "cannot unroll recursion at {a}"
  if n == ``And.casesOn || n == ``Prod.casesOn then
    let a ← mkAppM (if n == ``And.casesOn then ``And.left else ``Prod.fst) #[xs[3]!]
    let b ← mkAppM (if n == ``And.casesOn then ``And.right else ``Prod.snd) #[xs[3]!]
    let u := mkAppN e.getAppFn (xs.extract 0 5)
    let v := mkApp2 xs[4]! a b
    let eq ← mkAppM (if n == ``And.casesOn then ``unAnd else ``unPair) #[xs[2]!,xs[3]!,xs[4]!]
    return ← align ρ u v eq (xs.extract 5 xs.size)
  if n == ``dite then
    let pr := xs[1]!
    if pr.isAppOf ``Eq && (← withReducible (isDefEq pr.appFn!.appArg! pr.appArg!)) then
      let u := mkApp xs[3]! (← mkEqRefl pr.appArg!)
      return ← witness ρ (mkAppN u (xs.extract 5 xs.size))
    for y in ρ.xs, h in ρ.hs do
      unless ← isDefEq pr y do continue
      let eq := mkAppN (mkConst ``takeLeft e.getAppFn.constLevels!) ((xs.extract 0 5).push h)
      return ← align ρ (mkAppN e.getAppFn (xs.extract 0 5)) (mkApp xs[3]! h) eq (xs.extract 5 xs.size)
    let some h ← ρ.knownEq? (mkNot pr) | throwError "no evidence to choose branch {pr}, given {ρ.xs}"
    let eq := mkAppN (mkConst ``takeBranch e.getAppFn.constLevels!) ((xs.extract 0 5).push h)
    return ← align ρ (mkAppN e.getAppFn (xs.extract 0 5)) (mkApp xs[4]! h) eq (xs.extract 5 xs.size)
  if n == ``Bool.casesOn && ρ.fixed xs[1]! then
    let mot ← withLocalDeclD `b (mkConst ``Bool) fun b => do
      let c := mkApp4 e.getAppFn xs[0]! b xs[2]! xs[3]!
      mkLambdaFVars #[b] (← claim ρ c)
    let b := mkApp4 (mkConst ``Bool.casesOn [0]) mot xs[1]! (← witness ρ xs[2]!) (← witness ρ xs[3]!)
    return ← moreProof ρ b (xs.extract 4 xs.size)
  if n == ``Eq.mpr then return ← moreProof ρ (← move ρ xs (← witness ρ xs[3]!)) (xs.extract 4 xs.size)
  if n == ``Eq.ndrec then
    let pr ← transport ρ ``across xs[0]! xs[2]! xs[1]! xs[4]! xs[5]! xs[3]!
      (← witness ρ xs[3]!)
    return ← moreProof ρ pr (xs.extract 6 xs.size)
  if n.getPrefix == ``Atom then return ← atomProof ρ e
  if [``Build.program,``Meter.program,``Cmd.atom].contains n then return ← witness ρ xs.back!
  if [``Build.mk,``Meter.mk].contains n then return ← witness ρ e.appFn!.appArg!
  if [``LV.Jet.body,``LV.Program.code].contains n then
    return ← mkAppM ``Launch.body #[← witness ρ e.appArg!]
  if [``LV.Jet.tape,``LV.Program.coins].contains n then
    return ← mkAppM ``Launch.coins #[← witness ρ e.appArg!]
  if [``LV.Jet.mk,``LV.Program.mk].contains n then
    return ← mkAppM ``Launch.intro #[← witness ρ e.appFn!.appArg!,← witness ρ e.appArg!]
  if n == ``LV.Source.empty then return mkApp (mkConst ``Coins.empty) ρ.zone
  if n == ``LV.Source.fair then return mkApp (mkConst ``Coins.fair) ρ.zone
  if n == ``LV.Source.pair then
    return ← mkAppM ``Coins.both #[← witness ρ e.appFn!.appArg!,← witness ρ e.appArg!]
  if n == ``LV.Source.array then
    return ← mkAppM ``Coins.array #[← nat ρ e.appFn!.appArg!,← witness ρ e.appArg!]
  if n.getPrefix == ``Cmd && (← getEnv).contains (n.updatePrefix ``Emits) then
    let count := if [``Cmd.seq,``Cmd.pair,``Cmd.table,``Cmd.alarm].contains n then 2 else 3
    let ps ← (xs.extract (xs.size-count) xs.size).mapM (witness ρ)
    return ← mkAppM (n.updatePrefix ``Emits) ps
  if ty.isConstOf ``Nat then return ← nat ρ e
  if ty.isAppOf ``Fin then return ← fin ρ e
  if ρ.fixed e then
    if ty.isAppOf ``Cmd then return mkApp2 (mkConst ``Emits.fixed) ρ.zone (← eraseCmd e)
  throwError "no generator registered for {n} in {e}"

end

end WLMI.Setup.Derive
