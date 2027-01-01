import FastLDMI.Invocation.Resolver
import Lean

/-! # Abstracting over the subcall interface in elaborated proof terms

The transformation is substitution under one additional binder.
Only closed definitions, theorems and single-constructor records are copied. Calls and their
termination rule become projections from the binder. All generated
declarations are checked by the Lean kernel through ordinary addDecl.
-/

namespace FastLDMI.Invocation.Abstraction
open Lean

def target (n : Name) : Name :=
  if n == ``Pulse.call then ``Resolver.execute
  else if n == ``Pulse.call_run then ``Resolver.agrees
  else `FastLDMI.Invocation.Lifted ++ n

partial def rename (s : NameSet) (dispatch : Expr) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .const n us => if s.contains n then some (mkApp (.const (target n) us) dispatch) else none
    | .proj n i a => if s.contains n then some (.proj (target n) i (rename s dispatch a)) else none
    | _ => none

def liftExpr (s : NameSet) (e : Expr) : Expr :=
  let dispatch := mkFVar ⟨`dispatch⟩
  (rename s dispatch e).abstract #[dispatch]

def add (s : NameSet) (c : ConstantInfo) : CoreM Unit := do
  let n := target c.name
  let a := mkConst ``Resolver
  let t := mkForall `dispatch .default a (liftExpr s c.type)
  let v : Expr → Expr := fun e => mkLambda `dispatch .default a (liftExpr s e)
  match c with
  | .defnInfo d =>
    unless d.safety == .safe do throwError "Expected a safe definition at {d.name}"
    addDecl <| .defnDecl {d with name := n, type := t, value := v d.value, all := [n]}
  | .thmInfo d =>
    addDecl <| .thmDecl {d with name := n, type := t, value := v d.value, all := [n]}
  | .inductInfo d =>
    unless !d.isUnsafe && d.all == [d.name] && d.ctors.length == 1 do
      throwError "Expected a safe single-constructor record at {d.name}"
    let some (.ctorInfo k) := (← getEnv).find? d.ctors.head! |
      throwError "Missing constructor for {d.name}"
    let u := mkForall `dispatch .default a (liftExpr (s.insert d.name) k.type)
    addDecl (.inductDecl d.levelParams (d.numParams + 1)
      [⟨n,t,[⟨target k.name,u⟩]⟩] false)
  | _ => throwError "Unexpected declaration in replay at {c.name}"

def initial : NameSet :=
  (({} : NameSet).insert ``Pulse.call).insert ``Pulse.call_run

def generate (plan : Array Name) : CoreM Unit := do
  let original ← getEnv
  let mut s := initial
  for n in plan do
    if s.contains n then throwError "Repeated declaration {n}"
    let some c := original.find? n | throwError "Missing declaration {n}"
    try add s c catch e => throwError "Abstracting {n} failed\n{e.toMessageData}"
    s := s.insert n
    if let .inductInfo v := c then
      s := (s.insert v.ctors.head!).insert (n ++ `rec)

end FastLDMI.Invocation.Abstraction
