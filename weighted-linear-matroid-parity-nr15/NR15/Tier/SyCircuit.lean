import NR15.Run.Circuit
open Lean Meta Elab Tactic
namespace NR15.Run.TierCompiler
open NR53
variable {F X : Type} [Field F] [DecidableEq F]

theorem integer {a : X → ℕ} (p : Fixed F a) :
    Fixed F (fun x => ((a x):ℤ)) :=
  (p.scale (.int 1)).congr (fun _ => mul_one _)

theorem conjunction {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (d : Fixed F (fun x => decide (p x))) (e : Fixed F (fun x => decide (q x))) :
    Fixed F (fun x => decide (p x ∧ q x)) :=
  (both d e).congr (fun _ => by simp)

theorem convertIte {Y : Type} {p : X → Prop} [h : DecidablePred p] [k : DecidablePred p]
    {f g : X → Y} (d : Fixed F (fun x => @decide (p x) (k x))) (a : Fixed F f) (b : Fixed F g) :
    Fixed F (fun x => @ite Y (p x) (h x) (f x) (g x)) :=
  (@alternative F X Y _ _ f g p k d a b).congr (fun x => by rw [Subsingleton.elim (h x) (k x)])


structure Setup where
  arg : Expr
  F : Expr
  field : Expr
  dec : Expr
  X : Expr
  refs : Array (Expr × Expr)

def prepare (x t : Expr) : MetaM Setup := do
  let a := t.getAppArgs
  let mut refs := #[]
  for h in ← getLCtx do
    if !h.isImplementationDetail && h.type.isAppOfArity ``Fixed 6 then
      refs := refs.push (h.type.appArg!, h.toExpr)
  return ⟨x,a[2]!,a[3]!,a[4]!,a[0]!,refs⟩

private def trim (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isLet then e.letBody!.instantiate1 e.letValue! else e

def build (c : Setup) : Nat → Expr → MetaM Expr
  | 0, e => throwError "Circuit depth exceeded on {e}"
  | n+1, v => do
    let e := trim v
    let x := c.arg
    let recu := build c n
    if e == x then
      return mkAppN (mkConst ``Fixed.var) #[c.X,c.F,c.field,c.dec]
    let t ← inferType e
    if !e.containsFVar x.fvarId! then
      let lit? := if t.isConstOf ``Nat then some ``Fixed.num
        else if t.isConstOf ``Int then some ``Fixed.int
        else if t.isConstOf ``Bool then some ``Fixed.bit
        else if t == c.F then some ``Fixed.lit
        else none
      if let some name := lit? then
        return mkAppN (mkConst name) #[c.X,c.F,c.field,c.dec,e]
    if e.isLet then return ← recu e
    let a := e.getAppArgs
    let k := e.getAppFn.constName?.getD .anonymous
    if ((k == ``Prod.fst || k == ``Prod.snd) && a.size > 3) || (k == ``store && a.size > 4) || (k == ``ite && a.size > 5) then
      return ← mkAppM ``Fixed.get #[← recu e.appFn!, ← recu e.appArg!]
    if e.isLambda && !(e.bindingBody!.hasLooseBVar 0) then
      return ← mkAppM ``Fixed.empty #[← recu e.bindingBody!]
    if k == ``ite then
      let p := a[1]!
      let d := a[2]!
      let l ← recu a[3]!
      let r ← recu a[4]!
      if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``true then
        return ← mkAppM ``Fixed.branch #[← recu p.appFn!.appArg!, l, r]
      let check ← mkDecide p
      let test ← recu check
      let j ← mkLambdaFVars #[x] p
      let dj ← mkLambdaFVars #[x] d
      let dk ← mkLambdaFVars #[x] check.appArg!
      return ← mkAppOptM ``convertIte #[some c.F,some c.X,some c.field,some c.dec,some t,
        some j,some dj,some dk,none,none,some test,some l,some r]
    if k == ``Decidable.decide then
      let p := trim a[0]!
      let f := p.getAppFn.constName?.getD .anonymous
      let b := p.getAppArgs
      if f == ``Not || f == ``Ne then
        let prop ← if f == ``Not then pure b[0]! else mkEq b[1]! b[2]!
        let test ← mkDecide prop
        let h ← recu test
        return ← mkAppOptM ``neg #[some c.F,some c.X,some c.field,some c.dec,
          some (← mkLambdaFVars #[x] prop),some (← mkLambdaFVars #[x] test.appArg!),some h]
      if f == ``And then
        let s ← mkDecide b[0]!
        let t ← mkDecide b[1]!
        return ← mkAppOptM ``conjunction #[some c.F,some c.X,some c.field,some c.dec,
          some (← mkLambdaFVars #[x] b[0]!),some (← mkLambdaFVars #[x] b[1]!),
          some (← mkLambdaFVars #[x] s.appArg!),some (← mkLambdaFVars #[x] t.appArg!),
          some (← recu s),some (← recu t)]
      if b.size < 2 then throwError "Not a comparison {e}"
      let l := b[b.size - 2]!
      let r := b.back!
      let u ← inferType l
      let key := if f == ``Eq then
          if u.isConstOf ``Nat then ``Fixed.eq else if u.isConstOf ``Bool then ``same
          else if u.isConstOf ``Int then ``intEq else ``fieldEq
        else if f == ``LT.lt then ``Fixed.lt
        else if f == ``LE.le && u.isConstOf ``Int then ``Fixed.le
        else if f == ``LE.le then ``le
        else Name.anonymous
      if key != .anonymous then return ← mkAppM key #[← recu l, ← recu r]
    if k == ``store then
      return ← mkAppM ``Fixed.put #[← recu a[1]!,← recu a[2]!,← recu a[3]!]
    let unary := if k == ``Int.ofNat || k == ``Nat.cast || k == ``NatCast.natCast then ``integer
      else if k == ``Prod.fst then ``Fixed.fst
      else if k == ``Prod.snd then ``Fixed.snd
      else if k == ``Bool.not then ``inv
      else if k == ``Int.toNat then ``Fixed.clip
      else if k == ``Neg.neg then (if t.isConstOf ``Int then ``oppositeInt else ``opposite)
      else Name.anonymous
    if unary != .anonymous then return ← mkAppM unary #[← recu a.back!]
    let op (n i f : Name) := if t.isConstOf ``Nat then n else if t.isConstOf ``Int then i else f
    let binary := if k == ``Prod.mk then ``Fixed.pair
      else if k == ``HAdd.hAdd then op ``Fixed.inc ``Fixed.plus ``Fixed.add
      else if k == ``HSub.hSub then op ``Fixed.dec ``Fixed.minus ``Fixed.sub
      else if k == ``HMul.hMul then op ``Fixed.times .anonymous ``Fixed.mul
      else if k == ``HDiv.hDiv then op ``Fixed.quot .anonymous ``Fixed.div
      else if k == ``HMod.hMod then ``Fixed.rem
      else if k == ``min then ``smaller
      else if k == ``max then ``larger
      else if k == ``Bool.and then ``both
      else if k == ``Bool.or then ``either
      else Name.anonymous
    if binary != .anonymous then return ← mkAppM binary #[← recu a[a.size-2]!,← recu a.back!]
    if e.isApp then
      for (f,h) in c.refs do
        if f == e.appFn! then
          if e.appArg! == x then return h
          return ← mkAppM ``Fixed.seq #[← recu e.appArg!,h]
      if (← inferType e.appArg!).isConstOf ``Nat && e.appFn!.containsFVar x.fvarId! &&
          (e.getAppFn.isFVar || e.appFn!.isAppOf ``Prod.fst ||
           e.appFn!.isAppOf ``Prod.snd || e.appFn!.isAppOf ``store) then
        return ← mkAppM ``Fixed.get #[← recu e.appFn!, ← recu e.appArg!]
    if let some e' ← unfoldDefinition? e (ignoreTransparency := true) then
      return ← recu e'
    if e.isApp && (← inferType e.appArg!).isConstOf ``Nat then
      return ← mkAppM ``Fixed.get #[← recu e.appFn!,← recu e.appArg!]
    throwError "Unrecognized elementary expression {e}"

elab "wireStep" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Fixed 6 do throwError "Expected NR53.Fixed"
  let p ← withLocalDeclD `x t.getAppArgs[0]! fun x => do
    let c ← prepare x t
    build c 300 (mkApp t.appArg! x)
  unless ← isDefEq (← inferType p) t do
    throwError "Circuit has unexpected type {← inferType p}"
  closeMainGoal `circuit p

end NR15.Run.TierCompiler

