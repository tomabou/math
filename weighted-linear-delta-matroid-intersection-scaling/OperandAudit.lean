import FastLDMI.Main
import FastLDMI.OperandChecks
import FastLDMI.Audit.Pair.Method
import FastLDMI.Audit.Pair.Moves
import FastLDMI.Audit.Operands.History
import FastLDMI.Audit.Operands.Service
import FastLDMI.Audit.Operands.Successor
import FastLDMI.ServiceFees.Transfer
import FastLDMI.Execution.Recording.Execute
import Lean

/-!
# Additional diagnostics on the elaborated operands of the running program

The six original roots and the stored, recording, movement, and service
roots are inspected. This diagnostic follows local let
bindings and inspects the receiver of a projection, its extra arguments
when the field is itself a function, and fields inside constructors.
It also checks the actual partial uses of Pulse.ref and the four
higher-order selectors in Spoke. The corresponding execution refinements
are in FastLDMI.OperandChecks.

This syntactic regression check is not a premise of the LDMI theorem.
An allowed name is not a license to substitute a different implementation.
-/
namespace OperandAudit
open Lean

def localName (n : Name) : Bool :=
  [`FastLDMI,`LDMI,`OAI,`_private.FastLDMI,`_private.LDMI,`_private.OAI].any (·.isPrefixOf n)

def children (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo c => c.value.getUsedConstants
  | .opaqueInfo c => c.value.getUsedConstants
  | .inductInfo c => c.ctors.toArray
  | .ctorInfo c => c.type.getUsedConstants
  | _ => #[]

def val? (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo c => some c.value
  | .opaqueInfo c => some c.value
  | .ctorInfo c => some c.type
  | _ => none

def short (n : Name) : String :=
  if (`FastLDMI).isPrefixOf n then (n.toString.drop 9).toString else n.toString

def next (ty : Option Expr) : Bool × Option Expr :=
  match ty with
  | some (.forallE _ _ body info) => (info == .default, some body)
  | _ => (true, none)

def onlyData (env : Environment) (n : Name) (args : Array Expr) : Array Expr := Id.run do
  let mut r := #[]
  let mut ty := (env.find? n).map ConstantInfo.type
  for e in args do
    let (keep,t) := next ty
    if keep then r := r.push e
    ty := t
  return r

/-- A source-level local argument, a local definition, or a value
just returned by the given monadic instruction. -/
inductive Source where
  | input
  | localDef (e : Expr)
  | yielded (n : Name)
  deriving Inhabited

abbrev Ctx := List Source

def call (h : String) (xs : List String) : String :=
  if xs.isEmpty then h else h ++ "(" ++ String.intercalate "," xs ++ ")"

/-- '_' means a local argument, literal, or a record of such values,
possibly followed by projections. Every other application stays visible
in the skeleton, including an application of an unnamed function.
A depth overrun is rejected, never treated as a local. -/
partial def skeleton (env : Environment) (d : Ctx) (e : Expr) (fuel : Nat) : String := Id.run do
  if fuel == 0 then return "DEPTH"
  let fn := e.consumeMData.getAppFn.consumeMData
  let a := e.consumeMData.getAppArgs
  let lower (xs : Array Expr) := xs.toList.map fun x => skeleton env d x (fuel-1)
  let simple (h : String) (xs : Array Expr) :=
    let z := lower xs
    if z.all (· == "_") then "_" else call h z
  match fn with
  | .const n _ =>
    if n == `OfNat.ofNat && a.size == 3 && a[1]!.isLit then return "_"
    if let some p := env.getProjectionFnInfo? n then
      let xs := a.extract p.numParams a.size
      if [`FastLDMI.Pulse.time,`FastLDMI.MM.Result.cost,
          `FastLDMI.Numeric.Dispatch.Value.ticks,`FastLDMI.Spoke.Tick.time,
          `FastLDMI.Arms.Dag.Measured.time].contains n then
        return call ("clock:" ++ short n) (lower xs)
      if xs.size == 1 then return simple ("." ++ short n) xs
      let dom := if [`HAdd.hAdd,`HMul.hMul,`LT.lt].contains n && !a.isEmpty then
          ":" ++ short (a[0]!.getAppFn.constName?.getD .anonymous) else ""
      return call ("@" ++ short n ++ dom) (lower xs)
    if let some (.ctorInfo s) := env.find? n then
      let xs := a.extract s.numParams a.size
      if n == `FastLDMI.MM.Result.mk || xs.size != s.numFields then return call ("#" ++ short n) (lower xs)
      if n == `Fin.mk || n == `Subtype.mk then
        return simple (short n) (xs.extract 0 1)
      return simple (short n) xs
    return call (short n) (lower (onlyData env n a))
  | .bvar i =>
    let some t := d[i]? | return "UNBOUND"
    match t with
    | .localDef v =>
      let h := skeleton env (d.drop (i+1)) v (fuel-1)
      if a.isEmpty then return h
      return call ("apply:" ++ h) (lower a)
    | _ => return if a.isEmpty then "_" else call ("apply#" ++ toString i) (lower a)
  | .lam _ _ b _ =>
    let h := skeleton env (.input::d) b (fuel-1)
    return call "lambda" (h :: lower a)
  | .letE _ _ v b _ =>
    let h := skeleton env (.localDef v::d) b (fuel-1)
    return call "let" (h :: lower a)
  | .proj n i x =>
    if a.isEmpty then return simple ("." ++ short n ++ toString i) #[x]
    return call ("@" ++ short n ++ toString i) (lower (#[x] ++ a))
  | .lit _ => return if a.isEmpty then "_" else "APPLIED_LITERAL"
  | _ => return "UNKNOWN"

/-- Nil means a combinator outside this check. The list names the
explicit *data* arguments, not continuations. Continuation bodies are
still visited. -/
def positions (n : Name) : List Nat :=
  if n == `FastLDMI.Spoke.Tick.plain then [0] else match n with
  | .str (.str (.str .anonymous "FastLDMI") "Pulse") op =>
    match op with
    | "invoke" | "ref" | "fst" | "snd" | "test" | "cases" | "inspect" | "view" | "neg"
    | "tab" | "mask" | "fzero" | "finv" | "fneg" | "intNeg" | "vector"
    | "head" | "parity" | "toNat" | "odd" | "history" => [0]
    | "cell" | "put" | "equal" | "flip" => [0,1,2]
    | "roll" | "steps" => [0,2]
    | "walk" | "loop" | "propose" | "advance" => [1,2]
    | "eval" => [1]
    | "call" => [2,3]
    | "join" | "read" | "bit" | "intLT" | "intLE" | "intAdd" | "intSub" | "intEq"
    | "plus" | "minus" | "lt" | "le" | "low" | "xor" | "fadd" | "fsub" | "fmul"
    | "both" | "either" | "cons" | "restrict" | "scalar" | "collect" | "fill"
    | "countOn" | "sumOn" | "edit" => [0,1]
    | _ => []
  | _ => []

def higher (n : Name) : Bool :=
  [`FastLDMI.Global.Spoke.project,`FastLDMI.Global.Spoke.access,
   `FastLDMI.Global.Delivery.Stage.mk,`FastLDMI.TS2.Local.Desk.mk,
   `FastLDMI.TS2.Rates.desk].contains n

def wanted (n : Name) : Bool := !((positions n).isEmpty) || higher n

def simpleApplication (env : Environment) (d : Ctx) (e : Expr) : String := Id.run do
  let a := e.consumeMData
  let fn := a.getAppFn
  if let .bvar i := fn then
    if let some (.yielded n) := d[i]? then return "bound:" ++ short n
  if let some n := fn.constName? then
    if env.isProjectionFn n then return short n ++ "/" ++ toString a.getAppNumArgs ++ "=" ++ skeleton env d a 24
  return skeleton env d a 24

def passing (n : Name) (a : Array Expr) (i : Nat) : Source := Id.run do
  if n == `Bind.bind && i == 5 then
    if let some op := a[4]!.getAppFn.constName? then return .yielded op
  return .input

/-- Repeated signatures for direct layouts and coercions. No wildcard
matches a nested application. In particular, coercing an equivalence
to a handle is separate from invoking it at an index. -/
def repeated (kind s : String) : Bool :=
  match s with
  | "TS2.Strip.fin(_)" | "Redo.slots(_)" | "Tier.Emit.ordinal(_)"
  | "TS2.Recursive.pairs(_)" | "Quay.fin(_)" | "Quay.row(_)" | "Quay.axis(_,_)" =>
    ["Pulse.tab:0","Pulse.fill:0","Pulse.fill:1","Pulse.flip:0","Pulse.flip:1",
      "Pulse.equal:0","Pulse.mask:0"].contains kind
  | "@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_)" =>
    ["Pulse.ref:0","Pulse.flip:2","Pulse.join:0"].contains kind
  | "@DFunLike.coe(EquivLike.toFunLike,_)" =>
    ["Pulse.ref:0","Pulse.read:0"].contains kind
  | "@DFunLike.coe(EquivLike.toFunLike,Equiv.symm(_))" => kind == "Pulse.read:0"
  | "LDMI.Axis.indices(_)" =>
    ["Pulse.ref:0","Pulse.roll:0","Pulse.walk:2","Pulse.vector:0","Pulse.steps:0"].contains kind
  | "LDMI.Axis.len(_)" =>
    ["Pulse.ref:0","Pulse.le:0","Pulse.plus:0","Pulse.restrict:0"].contains kind
  | "List.isEmpty(_)" | "Equiv.symm(_)" | "Fin.castAdd(_,_)" => kind == "Pulse.ref:0"
  | "Fin.castSucc(_)" => ["Pulse.ref:0","Pulse.put:2","Pulse.read:1"].contains kind
  | "Fin.last(_)" => ["Pulse.ref:0","Pulse.roll:2"].contains kind
  | "Nat.cast(_)" => ["Pulse.ref:0","Pulse.intSub:0"].contains kind
  | "Pulse.roll:4/1" | "Pulse.tab:3/1" => kind == "partial"
  | _ => false

structure Report where
  seen : NameSet := {}
  operands : Nat := 0
  refs : Nat := 0
  partials : Nat := 0
  links : Nat := 0
  extra : Array String := #[]
  deriving Inhabited

abbrev Check := StateM Report

def register (site : Name) (kind : String) (s : String) : Check Unit := do
  if s == "_" || repeated kind s then return
  modify fun r => {r with extra := r.extra.push (short site ++ " " ++ kind ++ " " ++ s)}

partial def scan (env : Environment) (site : Name) (d : Ctx) (e : Expr)
    (parent : Name := .anonymous) (j : Nat := 0) (b : Source := .input) : Check Unit := do
  let fn := e.consumeMData.getAppFn.consumeMData
  let a := e.consumeMData.getAppArgs
  let n := fn.constName?.getD .anonymous
  if !a.isEmpty then
    if fn.isLambda then
      scan env site d (mkAppN fn a).headBeta parent j b
      return
    if let .bvar i := fn then
      if let some (.localDef u) := d[i]? then
        let h := u.consumeMData.getAppFn
        if h.isLambda || h.isBVar || h.constName?.any wanted then
          scan env site d (mkAppN (u.liftLooseBVars 0 (i+1)) a) parent j b
          return
  if n == `FastLDMI.Pulse.ref then
    if a.size == 2 then modify fun r => {r with refs := r.refs+1}
    else
      modify fun r => {r with partials := r.partials+1}
      register site "partial" s!"{short parent}:{j}/{a.size}"
  if higher n then
    let xs := onlyData env n a
    modify fun r => {r with links := r.links+1}
    register site "link" (short n ++ ":" ++
      String.intercalate "," (xs.toList.map (simpleApplication env d)))
  if !(positions n).isEmpty then
    let xs := onlyData env n a
    for i in positions n do
      if let some x := xs[i]? then
        modify fun r => {r with operands := r.operands + 1}
        let shape := skeleton env d x 48
        if shape != "_" then register site (short n ++ ":" ++ toString i) shape
  for i in [:a.size] do
    scan env site d a[i]! n i (passing n a i)
  match fn with
  | .lam _ _ x _ => scan env site (b::d) x parent j
  | .letE _ _ v x _ =>
    scan env site d v parent j
    scan env site (.localDef v::d) x parent j
  | .proj _ _ x => scan env site d x parent j
  | _ => pure ()

def directReturn (e : Expr) : Bool :=
  match e with
  | .lam _ _ x _ | .mdata _ x => directReturn x
  | .letE _ _ _ x _ => directReturn x
  | _ => e.getAppFn.isConstOf `FastLDMI.Pulse.ref

private def roots : Array Name :=
  #[`FastLDMI.Executes,`FastLDMI.Evaluates,`FastLDMI.Global.Program.Transcript.cost,
    `FastLDMI.Operates,`FastLDMI.operationCount,`FastLDMI.Instructions,
    `FastLDMI.Saved.Runs,`FastLDMI.Saved.price,
    `FastLDMI.Recording.Records,`FastLDMI.Recording.Bill,
    `FastLDMI.Movement.Runs,`FastLDMI.Movement.time,
    `FastLDMI.ServiceSteps.Emits,`FastLDMI.ServiceSteps.bill,
    `FastLDMI.ServiceSteps.method,`FastLDMI.ServiceSteps.namedBill,
    `FastLDMI.ServiceSteps.primitives,`FastLDMI.ServiceSteps.invocations]

def gather (env : Environment) (seeds : Array Name) : Check Unit := do
  let mut todo := seeds
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if (← get).seen.contains n then continue
    modify fun r => {r with seen := r.seen.insert n}
    let some ci := env.find? n | continue
    let ns := children ci
    for u in ns do
      if localName u then todo := todo.push u
    if ns.any wanted then
      if let some x := val? ci then
        if directReturn x then register n "forward" "Pulse.ref"
        scan env n [] x

/- Site-level records. Each row is
     definition   operation:explicitArgument   operand skeleton
   with zero-based arguments. A partial record gives the parent and its
   full argument position, followed by the arity actually supplied.
   A link records the producer or actual selectors. Repeated rows count
   separate occurrences. Body shape is deliberately not encoded by a
   hash, so a changed exception can be located and reviewed directly. -/

/-- Producer and callback sites used by OperandChecks. -/
private def links : String := r#"
Global.Clay.consult link Global.Spoke.access:_,Global.Clay.Sheet.e/5=_,Arbor.Bed.m/3=_,_,Global.Spoke.Cell.price/2=@Global.Spoke.Cell.price
Global.Press.compile link Global.Delivery.Stage.mk:bound:Global.Press.maskAt,bound:Global.Press.ranking,bound:Global.Press.index,bound:Pulse.cons,bound:Pulse.ref
Global.Spoke.issue link Global.Spoke.project:_,_,Global.Spoke.Cell.matrix/2=@Global.Spoke.Cell.matrix
Global.Spoke.issue link Global.Spoke.project:_,_,Global.Spoke.Cell.support/2=@Global.Spoke.Cell.support
Global.Spoke.makeSlots link Global.Spoke.access:_,_,_,_,Global.Spoke.Cell.height/2=@Global.Spoke.Cell.height
Global.Spoke.physical link Global.Spoke.project:_,_,Global.Spoke.Cell.matrix/2=@Global.Spoke.Cell.matrix
Global.Strip.zeroStage link Global.Delivery.Stage.mk:EmptyCollection.emptyCollection/2=.EmptyCollection.emptyCollection(Finset.instEmptyCollection),lambda(lambda(_)),_,_,lambda(Pulse.join(_,lambda(_)))
Platter.seed link Global.Spoke.access:_,bound:Pulse.tab,_,_,Global.Spoke.Cell.height/2=@Global.Spoke.Cell.height
Platter.seed link Global.Spoke.access:_,bound:Pulse.tab,_,_,Global.Spoke.Cell.price/2=@Global.Spoke.Cell.price
Platter.seed link Global.Spoke.project:_,_,Global.Spoke.Cell.support/2=@Global.Spoke.Cell.support
TS2.Rates.desk link TS2.Local.Desk.mk:MM.Kernels.wide/1=_,MM.Kernels.menu/1=_,TS2.Rates.Scalar.tune(_),TS2.Rates.pack(_,_,_)
TS2.Rates.family link TS2.Rates.desk:_,_,TS2.Rates.block(_),lambda(lambda(TS2.Oracle.light(_)))
TS2.Rates.family link TS2.Rates.desk:_,_,_,lambda(lambda(apply#2(_)))
"#

/-- Other partial references. The two bare forwarders return a zero or the identity. -/
private def passingCases : String := r#"
Gliding.Layering.walk partial Gliding.Layering.Out.mk:4/1
Global.Cache.Rig.update partial Global.Cache.Rig.adjust:11/1
Global.Spoke.instant forward Pulse.ref
Global.Spoke.instant partial [anonymous]:0/1
TS2.Flat.prefer partial Pulse.cases:4/1
TS2.Oracle.pointer partial Pulse.view:5/1
TS2.Transfer.pointer partial Pulse.view:5/1
Tier.Contact.merge partial Pulse.cases:4/1
Tier.Trial.owner partial Pulse.view:4/1
Tier.Trial.owner partial Pulse.view:5/1
Tier.Visible.zeroCell forward Pulse.ref
"#

/-- Dependent loop bounds, copied lengths, range cursors, public dimensions. -/
private def extent : String := r#"
Global.Feed.array Pulse.flip:0 Redo.slots(List.length(_))
Global.Feed.array Pulse.ref:0 List.length(_)
Global.Feed.pass Pulse.ref:0 List.length(_)
Global.Slate.fromList Pulse.ref:0 Global.Slate.Plan.mk(List.length(_),_,_,_,_,_)
Global.Slate.fromList Pulse.ref:0 List.length(_)
Heron.enlarge Pulse.tab:0 Quay.fin(List.length(_))
Heron.extend Pulse.tab:0 Quay.fin(List.length(_))
Heron.prior Pulse.tab:0 Quay.fin(List.length(_))
Prefer.choose Pulse.cons:1 List.finRange(_)
Prefer.record Pulse.roll:0 List.finRange(_)
Quay.parade Pulse.roll:0 List.finRange(_)
Rack.build Pulse.ref:0 List.length(_)
Rack.build Pulse.ref:0 Rack.Guide.mk(List.length(_),_,_)
TS2.Ambient.collect Pulse.roll:0 List.finRange(Fintype.card(_))
TS2.Ambient.equal Pulse.equal:0 TS2.Strip.fin(Fintype.card(_))
TS2.Ambient.fill Pulse.tab:0 TS2.Strip.fin(Fintype.card(_))
TS2.Ambient.mask Pulse.mask:0 TS2.Strip.fin(Fintype.card(_))
TS2.Chip.freeze Pulse.ref:0 List.length(_)
TS2.Chip.freeze Pulse.ref:0 List.length(_)
TS2.Chip.freeze Pulse.ref:0 TS2.Chip.Layout.mk(_,List.length(_),List.length(_),_,_,_,_)
TS2.Clock.send Pulse.roll:0 List.finRange(_)
TS2.Cross.setup Pulse.roll:0 List.finRange(_)
TS2.Loom.emit Pulse.restrict:0 List.length(_)
TS2.Loom.scope Pulse.restrict:0 List.length(_)
TS2.Planner.items Pulse.restrict:0 List.length(_)
TS2.Probe.many Pulse.roll:0 List.finRange(_)
Tier.Emit.emitBlock Pulse.roll:0 List.finRange(_)
Tier.Emit.emitRow Pulse.roll:0 List.finRange(_)
Tier.Stream.copy Pulse.tab:0 Tier.Emit.ordinal(List.length(_))
Tier.Trial.columns Pulse.fill:1 Tier.Emit.ordinal(Tier.Stream.GridSize(_,_))
Tier.Trial.principal Pulse.tab:0 Tier.Emit.ordinal(Tier.Stream.GridSize(_,_))
Tier.Trial.supports Pulse.tab:0 Tier.Emit.ordinal(Tier.Stream.GridSize(_,_))
"#

/-- Scalar index arithmetic, including branches retaining a successor index. -/
private def counter : String := r#"
Amber.travel Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
External.scale Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Fir.work Pulse.le:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Fir.work Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Gliding.Stations.assess Pulse.lt:0 @HMul.hMul:Nat(instHMul,_,_)
Global.Depot.climb Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Global.Depot.per Pulse.join:1 @HAdd.hAdd:Nat(instHAdd,_,_)
Global.Depot.per Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Global.Depot.push Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Heron.descending Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Jet.bucket Pulse.le:1 @HAdd.hAdd:Nat(instHAdd,_,_)
Jet.bucket Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Leap.Code.go Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Leap.Code.go Pulse.scalar:1 @HAdd.hAdd:Nat(instHAdd,_,_)
Platter.times Pulse.ref:0 @HMul.hMul:Nat(instHMul,_,_)
Pulse.advance Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Pulse.history Pulse.tab:0 Redo.slots(@HAdd.hAdd:Nat(instHAdd,_,_))
Pulse.loop Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Pulse.publish Pulse.put:1 Fin.succ(_)
Rack.store Pulse.tab:0 Redo.slots(@HAdd.hAdd:Nat(instHAdd,_,_))
River.divide Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Small.Code.go Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Spoke.repeatScan Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Buckets.gather Pulse.lt:1 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Buckets.gather Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Chip.row Pulse.minus:0 .Fin.val(Fin.succ(_))
TS2.Chip.row Pulse.minus:0 .Fin.val(Fin.succ(_))
TS2.Chip.sample Pulse.fill:1 TS2.Strip.fin(@HAdd.hAdd:Nat(instHAdd,_,_))
TS2.Front.sweep Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Planner.emitTree Pulse.ref:0 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Rates.Scalar.count Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
TS2.Strip.split Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Balance.solve Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Emit.emitLinear Pulse.fill:1 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Expose.unpack Pulse.ref:0 Fin.castAdd(@HAdd.hAdd:Nat(instHAdd,_,_),_)
Tier.Expose.unpack Pulse.ref:0 Fin.castAdd(@HAdd.hAdd:Nat(instHAdd,_,_),_)
Tier.Focus.scan Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Install.play Pulse.lt:1 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Install.play Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Pass.descend Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Small.padded Pulse.tab:0 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Stream.ordinary Pulse.tab:0 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Stream.ordinary Pulse.tab:0 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Stream.seed Pulse.fill:0 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Stream.seed Pulse.fill:1 Tier.Emit.ordinal(@HAdd.hAdd:Nat(instHAdd,_,_))
Tier.Traverse.scan Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Tier.Trial.project Pulse.ref:0 Fin.castAdd(@HAdd.hAdd:Nat(instHAdd,_,_),_)
Unroll.extract Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
"#

/-- Specialized handle, scalar and closure expressions under Pulse.ref. -/
private def reference : String := r#"
Brook.search Pulse.ref:0 Brook.support(_,_,_)
Brook.stubs Pulse.ref:0 Brook.support(_,_,_)
Falcon.finish Pulse.ref:0 Egret.dispatch(_,_,_,_)
Falcon.finish Pulse.ref:0 Egret.evaluate(_,_,_,_,_)
Falcon.finish Pulse.ref:0 Egret.recover(_,_,_)
Global.Cache.take Pulse.ref:0 Option.some(Eq.rec(_,_))
Global.Delivery.bucket Pulse.ref:0 @Global.Delivery.Stage.order(_,_)
Global.Marked.positivePivot Pulse.ref:0 Global.Marked.change(_,_,_,_,_)
Global.Marked.positivePivot Pulse.ref:0 Global.Marked.move(_,_,_,_)
Global.Press.compile Pulse.ref:0 Global.Press.core(_,_,_,_,_)
Global.Press.core Pulse.ref:0 Function.comp(_,_)
Global.Press.fast Pulse.ref:0 Global.Press.run(_,_,_,_,_)
Global.Press.ranking Pulse.ref:0 lambda(ite(Eq(_,_),_,_))
Global.Slate.emptyRow Pulse.ref:0 lambda(dite(@LT.lt:Nat(instLTNat,_,_),lambda(apply#2(_)),lambda(_)))
Global.Spoke.access Pulse.ref:0 apply#4(_)
Global.Spoke.project Pulse.ref:0 apply#2(_)
Global.fillMemory Pulse.ref:0 Scaling.Mark.restart(_)
Harvest.Code.numbering Pulse.ref:0 Harvest.Slot.mk(_,_,_,_,Harvest.Code.numbering._proof_4(_,_,_,_,_),Harvest.Code.numbering._proof_5(_,_,_,_,_),Harvest.Code.numbering._proof_6(_,_,_),Harvest.Code.numbering._proof_7(_,_,_))
Heron.directory Pulse.ref:0 Sum.elim(_,_)
Heron.install Pulse.ref:0 #Sum.inl
Heron.install Pulse.ref:0 Lagoon.frame(_,_,_,_,_,_,_,_,_,_,_,_)
Lagoon.search Pulse.ref:0 Lagoon.draw(_,_,_,_,_)
Lagoon.stub Pulse.ref:0 Lagoon.draw(_,_,_,_,_)
OrderTape.arrays Pulse.ref:0 OrderTape.paired(_,_,_,_,OrderTape.arrays._proof_2(_,_,_),OrderTape.arrays._proof_3(_,_,_))
Platter.commit Pulse.ref:0 Platter.touch(Redo.slots(_),_,_,_)
Pulse.scalar Pulse.ref:0 Pulse.Unary.apply(_,_)
Rack.Line.publish Pulse.ref:0 Rack.Line.contents(_)
Replay.Code.render Pulse.ref:0 Arbor.Bed.mk(_,_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_))
Replay.Code.save Pulse.ref:0 Arbor.Bed.mk(_,_,Replay.marked(_,_))
TS2.Ambient.fill Pulse.ref:0 Function.comp(_,@DFunLike.coe(EquivLike.toFunLike,_))
TS2.Ambient.mask Pulse.ref:0 TS2.Ambient.Layout.bits(_,_)
TS2.Launch.on Pulse.ref:0 TS2.Launch.main(_)
TS2.Local.body Pulse.ref:0 .TS2.Local.Sheet.worker(@TS2.Local.Desk.sheets(_,_,_))
TS2.Local.body Pulse.ref:0 .TS2.Strip.Rig.T(.TS2.Local.Sheet.rig(@TS2.Local.Desk.sheets(_,_,_)))
TS2.Loom.write Pulse.ref:0 TS2.Loom.built(_,_,_,_,_,_)
TS2.Planner.dispatch Pulse.ref:0 Arbor.unpack(_)
TS2.Select.paint Pulse.ref:0 Global.Finder.Record.mk(_,_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_),_)
TS2.Write.store Pulse.ref:0 TS2.Physical.State.mk(@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_),_,_)
Tier.Balance.run Pulse.ref:0 Tier.Bin.owner(_)
Tier.Batch.diskAt Pulse.ref:0 Tier.Bin.read(_)
Tier.Batch.markAt Pulse.ref:0 Tier.Bin.owner(_)
Tier.Batch.prior Pulse.ref:0 Tier.Bin.under(_)
Tier.Expose.uncover Pulse.ref:0 Option.some(Nat.cast(_))
Tier.Install.View.attach Pulse.ref:0 Tier.Install.View.value(_)
Tier.Stream.produce Pulse.ref:0 Tier.Stream.left(_)
Tier.Tiny.copy Pulse.ref:0 Arbor.Bed.mk(_,_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_))
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.owner(_)
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.owner(_)
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.read(_)
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.read(_)
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.under(_)
Tier.Traverse.replaceBank Pulse.ref:0 Tier.Bin.under(_)
Tier.Visible.clear Pulse.ref:0 LDMI.Axis.indices(Tier.Emit.ordinal(_))
Tier.Weak.link Pulse.ref:0 Tier.Weak.compose(_,_)
Tier.WeakPrice.combine Pulse.ref:0 Tier.Tiny.setB(_,_)
Vine.page Pulse.ref:0 River.sheet(_,_,_,_,_,_,_)
Weir.one Pulse.ref:0 Weir.combine(_,_,_)
Weir.raw Pulse.ref:0 Weir.combine(_,_,_)
"#

/-- Procedure arguments, including dead fallback defaults covered by CallAudit. -/
private def calls : String := r#"
Brook.compute Pulse.call:3 Brook.empty(_,_)
Dune.plant Pulse.call:3 Prod.mk(_,Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),Dune.empty(_,_)))
Platter.Concrete.issue Pulse.call:3 Global.Finder.Record.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),lambda(_),_,lambda(.EmptyCollection.emptyCollection(Finset.instEmptyCollection)))
Platter.Concrete.query Pulse.call:3 Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),_))
Platter.issue Pulse.call:3 Global.Finder.Record.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),lambda(_),_,lambda(.EmptyCollection.emptyCollection(Finset.instEmptyCollection)))
Platter.query Pulse.call:3 Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),_))
Reef.recover Pulse.call:3 .EmptyCollection.emptyCollection(Finset.instEmptyCollection)
TS2.Flat.init Pulse.call:3 TS2.Flat.unused(_)
TS2.Stitch.query Pulse.call:3 TS2.Stitch.empty(_,_)
TS2.Strip.solve Pulse.call:2 Finset.univ
TS2.Strip.solve Pulse.call:3 lambda(_)
"#

/-- Other direct operands. The Slate.hub occurrence lies in the erased reserve account. -/
private def operands : String := r#"
Cove.extra Pulse.equal:1 Basin.seat(_)
Cove.marks Pulse.bit:1 Basin.seat(_)
Former.choose Pulse.test:0 Former.choose.match_1(lambda(Bool),_,lambda(_),lambda(_))
Gliding.Crown.count Pulse.roll:2 .Pulse.val(Pulse.tab(_,lambda(Pulse.ref(_))))
Gliding.Ferry.launch Pulse.eval:1 Unit.unit
Global.Delivery.evaluate Pulse.read:0 Matrix.transpose(_)
Global.Depot.make Pulse.tab:0 Global.Depot.axis(_,_)
Global.Depot.make Pulse.tab:0 Global.Depot.axis(_,_)
Global.Feed.decode Pulse.roll:0 LDMI.Axis.indices(Redo.slots(_))
Global.Finder.EmitWire.grid Pulse.fill:0 Arms.Emit.axis(_,_)
Global.Finder.EmitWire.grid Pulse.fill:1 Arms.Emit.axis(_,_)
Global.Press.core Pulse.join:1 Global.Press.shifted(_,_)
Global.Slate.emptyRow Pulse.tab:0 Global.Slate.fin(_)
Global.Slate.hub Pulse.collect:1 Small.sons(_,_)
Global.Spiral.testSize Pulse.lt:0 .Prod.snd(.Numeric.Dispatch.Value.out(Numeric.Dispatch.eval(Global.Spiral.layout,_)))
Global.Strip.zeroStage Pulse.join:1 lambda(_)
Heron.buckets Pulse.tab:0 Quay.fin(LDMI.Axis.len(_))
Lagoon.values Pulse.join:1 Fen.widen(_,_)
Quay.extend Pulse.equal:2 Basin.hub(_)
Quay.included Pulse.equal:2 Basin.hub(_)
Quay.pairUp Pulse.join:0 Basin.seat(_)
Quay.pairUp Pulse.join:1 Basin.seat(_)
Quay.stage Pulse.join:0 Basin.gap(_)
Quay.stage Pulse.join:0 Basin.hub(_)
TS2.Ambient.equal Pulse.equal:1 @DFunLike.coe(EquivLike.toFunLike,_,_)
TS2.Ambient.equal Pulse.equal:2 @DFunLike.coe(EquivLike.toFunLike,_,_)
TS2.Flat.push Pulse.read:0 lambda(apply#5(_))
TS2.Front.collect Pulse.roll:0 LDMI.Axis.indices(TS2.Strip.fin(_))
TS2.Recursive.init Pulse.fill:0 TS2.Recursive.indexing(_)
TS2.Recursive.init Pulse.fill:1 TS2.Recursive.indexing(_)
TS2.Sparse.enter Pulse.read:0 lambda(apply#3(_))
TS2.Strip.carry Pulse.read:0 lambda(apply#9(_))
TS2.Transfer.display Pulse.mask:0 TS2.Transfer.axis(_)
TS2.Write.store Pulse.put:0 lambda(@TS2.Physical.State.grade(_,_))
Tier.Target.queueCode Pulse.roll:2 Tier.Target.Layout.empty(_)
Unroll.Number.find Pulse.roll:0 LDMI.Axis.indices(Redo.slots(_))
Wave.scan Pulse.countOn:1 Finset.univ
Wave.stock Pulse.countOn:1 Finset.univ
"#

/-- MM.Result calls. Here a clock field in a pair belongs to the charge
of the invoked routine. Its use as a scalar operand would be rejected.
The dispatch for Global.Spiral.execute is indexed by the supplied
Numeric.Machine.Prog, with its own value and clock. -/
private def handoffs : String := r#"
Subcalls.convoy Pulse.invoke:0 Gliding.Ruler.quoteAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),_,_)
Subcalls.convoy Pulse.invoke:0 Gliding.Ship.quote(Tier.Emit.ordinal(_),Global.both(_,_),_,_)
Subcalls.convoy Pulse.invoke:0 Gliding.Ruler.raiseAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Subcalls.convoy Pulse.invoke:0 Gliding.Convoy.perform(Tier.Emit.ordinal(_),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Boundary.run Pulse.invoke:0 Blocking.AxisPivot.run(_,_,_,_)
Batched.multiply Pulse.invoke:0 MM.Seed.run(_,_,_,_)
DTree.Root.pick Pulse.invoke:0 DTree.Root.project(lambda(lambda(lambda(lambda(lambda(lambda(lambda(apply#16(_,_,_,_,_,_,_)))))))),_,_,_,_,_,_,_,_)
DTree.Root.probe Pulse.invoke:0 #MM.Result.mk(Option.isSome(.MM.Result.value(DTree.Root.detect(_,_,_,_))),@HAdd.hAdd:Nat(instHAdd,clock:MM.Result.cost(DTree.Root.detect(_,_,_,_)),Arms.Dag.steps(_)))
External.fourth Pulse.invoke:0 MM.Bank.repeated(_,_)
External.sq Pulse.invoke:0 MM.Bank.repeated(_,_)
Former.dense Pulse.invoke:0 MM.Schur.generalized(_,_)
Former.dense Pulse.invoke:0 TimeSplit.run(_,_,_)
Forward.byIndex Pulse.invoke:0 MM.Schur.compressed(_,_,_,_)
Gliding.Boxes.sector Pulse.invoke:0 Gliding.Stations.limits(_,_,LDMI.Axis.indices(_))
Gliding.Carry.material Pulse.invoke:0 Gliding.Carry.lookup(_,_,Gliding.Carry.dense(_),_,_)
Gliding.Carry.right Pulse.invoke:0 #MM.Result.mk(@HSub.hSub(instHSub,apply#2(_,_),@HMul.hMul:[anonymous](instHMul,apply#2(_,@Motion.Decision.group(_,_)),Motion.Decision.rate(_,_))),Arms.Dag.steps(_))
Gliding.Cells.mark Pulse.invoke:0 apply#1(_)
Gliding.Cells.tab Pulse.invoke:0 apply#1(_)
Gliding.Convoy.advance Pulse.invoke:0 Gliding.Convoy.perform(_,_,_,_,_)
Gliding.Crown.mask Pulse.invoke:0 apply#1(_)
Gliding.Motor.snapshot Pulse.invoke:0 Gliding.Motor.probe(_,.MM.Result.value(Gliding.Crown.mask(_,lambda(#MM.Result.mk(Decidable.decide(Eq(@Motion.Decision.group(_,_),_)),Arms.Dag.steps(_))))),_,_)
Gliding.Ruler.low Pulse.invoke:0 Gliding.Ruler.raiseAll(_,_,_,_,_,_)
Gliding.Ruler.task Pulse.invoke:0 Gliding.Ruler.quoteAll(_,_,_,_,_,_)
Gliding.Session.action Pulse.invoke:0 Gliding.Session.replay(_,_,_,_,_)
Gliding.Ship.individual Pulse.invoke:0 Gliding.Ship.quote(_,_,_,_)
Gliding.Spool.fill Pulse.invoke:0 apply#1(_)
Gliding.Spool.pack Pulse.invoke:0 apply#2(_,_)
Gliding.Stations.count Pulse.invoke:0 Gliding.Stations.limits(_,_,LDMI.Axis.indices(_))
Gliding.Weak.program Pulse.invoke:0 Gliding.Flight.travel(_,_,_,_,_,_,_,_,_)
Gliding.Weak.program Pulse.invoke:0 Gliding.Weak.phase(_,_,LDMI.Axis.indices(_))
Global.Cache.applyBasis Pulse.invoke:0 MM.Schur.generalized(_,_)
Global.Cache.mul Pulse.invoke:0 TimeSplit.run(_,_,_)
Global.Spiral.execute Pulse.invoke:0 #MM.Result.mk(apply#2(_),Numeric.Machine.Prog.time(_,_))
Global.Sprint.reorient Pulse.invoke:0 Gliding.Layering.orient(_,_,Global.Sprint.orient._proof_1,_,_,_,_)
Global.restore Pulse.invoke:0 Blocking.AxisPivot.run(_,_,_,_)
Parcel.kernel Pulse.invoke:0 MM.Seed.run(_,_,_,_)
Parcel.plan Pulse.invoke:0 Gliding.sort(_,_)
Platter.Concrete.matrix Pulse.invoke:0 MM.Schur.generalized(_,_)
Platter.Grid.choose Pulse.invoke:0 MM.Bank.repeated(_,_)
Platter.Grid.choose Pulse.invoke:0 MM.Bank.seek(_,_,_,_)
Platter.Grid.run Pulse.invoke:0 MM.Seed.run(_,_,_,_)
Platter.matrix Pulse.invoke:0 MM.Schur.generalized(_,_)
Platter.qualify Pulse.invoke:0 MM.Bank.repeated(_,_)
Platter.qualify Pulse.invoke:0 MM.Bank.repeated(_,_)
Prefer.calculate Pulse.invoke:0 Adapt.start(_,_,_,_)
Prefer.choose Pulse.invoke:0 Adapt.pick(_,_,_,_)
Pulse.call Pulse.invoke:0 _private.FastLDMI.Pulse.Task.0.FastLDMI.Pulse.result(_,_,_)
Quay.pay Pulse.invoke:0 #MM.Result.mk(_,clock:Arms.Dag.Measured.time(_))
Redo.call Pulse.invoke:0 Adapt.motion(_,_,_,_,_,_)
Redo.solve Pulse.invoke:0 Odd.forest(_,_,_)
TS2.Activation.moving Pulse.invoke:0 Gliding.Epoch.travel(_,_,_,_,_,_,_,_,_)
TS2.Activation.moving Pulse.invoke:0 Gliding.Ship.warm(_,_,_,_,_)
TS2.Clock.halves Pulse.invoke:0 #MM.Result.mk(.Arms.Dag.Measured.result(Arms.DNS.bisect(_,_)),clock:Arms.Dag.Measured.time(Arms.DNS.bisect(_,_)))
TS2.Clock.wave Pulse.invoke:0 TimeSplit.panel(_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_),_)
TS2.Clock.wave Pulse.invoke:0 TimeSplit.run(_,_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_))
TS2.Cross.multiply Pulse.invoke:0 TimeSplit.run(_,_,_)
TS2.Front.one Pulse.invoke:0 MM.Schur.eliminate(_,_)
TS2.Front.table Pulse.invoke:0 TimeSplit.run(_,_,_)
TS2.Probe.mix Pulse.invoke:0 TimeSplit.run(_,_,_)
TS2.Sparse.blend Pulse.invoke:0 TimeSplit.run(_,@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_),@DFunLike.coe(EquivLike.toFunLike,Matrix.of,_))
TS2.Strip.multiply Pulse.invoke:0 TimeSplit.run(_,_,_)
TS2.Transfer.contact Pulse.invoke:0 TimeSplit.run(_,_,_)
TS2.Transfer.contact Pulse.invoke:0 TimeSplit.run(_,_,_)
Tier.Contact.run Pulse.invoke:0 Sweep.run(_,_,_,_,_,_)
Tier.Emit.assemble Pulse.invoke:0 Material.Pending.swapRun(_,_,_)
Tier.Emit.assemble Pulse.invoke:0 Material.Pending.swapRun(_,_,_)
Tier.Emit.scan Pulse.invoke:0 MM.Schur.compact(_)
Tier.Emit.scan Pulse.invoke:0 MM.Schur.compact(_)
Tier.Focus.dense Pulse.invoke:0 Material.materialize(_,_,_,_)
Tier.Forced.calculate Pulse.invoke:0 Adapt.start(_,_,_,_)
Tier.Forced.choose Pulse.invoke:0 Adapt.pick(_,_,_,List.finRange(_))
Tier.Forced.normalizeAt Pulse.invoke:0 MM.Schur.gather(_,List.finRange(_))
Tier.Forced.recover Pulse.invoke:0 Adapt.rewind(_,_,_)
Tier.Maximum.picker Pulse.invoke:0 Tier.Maximum.exchange(_,_,DTree.Index.ofAxis(_),_,_,_,_,_,_,_,_)
Tier.Maximum.picker Pulse.invoke:0 Tier.Maximum.solve(_,_,_,_,_)
Tier.Reform.control Pulse.invoke:0 Adapt.runWith(_,_,_,_,_,_,_,_)
Tier.Stream.process Pulse.invoke:0 Material.materialize(_,_,_,_)
Tier.Trial.pivot Pulse.invoke:0 MM.Schur.compressed(_,_,_,_)
Tier.Trial.solve Pulse.invoke:0 Odd.forest(_,_,_)
Tier.Visible.pivot Pulse.invoke:0 MM.Schur.compressed(_,_,_,_)
"#

open FastLDMI.Audit.Operands in
/-- The downstream witness must actually mention the registered name in
its statement. This check is independent of the syntax manifest. -/
private def witnesses : Array (Name × Name) := #[
  (``FastLDMI.Subcalls.convoy, ``FastLDMI.Pairing.convoy),
  (``FastLDMI.Boundary.run, ``FastLDMI.Pairing.pivot_time),
  (``FastLDMI.Global.Spoke.project, ``project_fields),
  (``FastLDMI.Global.Spoke.access, ``access_fields),
  (``FastLDMI.Global.Spoke.visit, ``visit_exact),
  (``FastLDMI.Global.Spoke.enlist, ``enlist_exact),
  (``FastLDMI.Global.Spoke.mkCell, ``makeCell_exact),
  (``FastLDMI.Global.Press.compile, ``Orders.compiled),
  (``FastLDMI.Global.Press.ranking, ``Orders.pair_paid),
  (``FastLDMI.Global.Strip.zeroStage, ``Orders.sentinel),
  (``FastLDMI.Global.Delivery.bucket, ``Orders.use_bucket),
  (``FastLDMI.TS2.Rates.family, ``Tuning.actual_desks),
  (``FastLDMI.TS2.Local.Desk.sheets, ``Tuning.view_for),
  (``FastLDMI.TS2.Local.body, ``Tuning.body_exact),
  (``FastLDMI.TS2.Local.solve, ``Tuning.solve_exact),
  (``FastLDMI.TS2.Rates.Scalar.tune, ``Tuning.tune_paid),
  (``FastLDMI.Gliding.Crown.count, ``count_exact),
  (``FastLDMI.Tier.Stream.copy, ``copy_exact),
  (``FastLDMI.Falcon.run, ``falcon)]

private def known : List String :=
  [links,passingCases,extent,counter,reference,calls,operands,handoffs].flatMap fun text =>
    (text.splitOn "\n").filter fun row => !row.isEmpty

/-- Occurrences reached only from the twelve additional roots. Repeats
can come from the type arguments of a dependent replay. Their exact
multiplicities are checked independently of the original manifest. -/
private def more : String := r#"
Audit.DemandTrace.dispatch Pulse.call:3 Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),Prod.mk(.EmptyCollection.emptyCollection(Finset.instEmptyCollection),_))
Audit.DemandTrace.take Pulse.ref:0 Option.some(Eq.rec(_,_))
Audit.DemandTrace.take Pulse.ref:0 Option.some(Eq.rec(_,_))
Audit.DemandTrace.take Pulse.ref:0 Option.some(Eq.rec(_,_))
Audit.HarvestTrace.advance Pulse.advance:1 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.advance Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.advance Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.extract Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.extract Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.history Pulse.tab:0 Redo.slots(@HAdd.hAdd:Nat(instHAdd,_,_))
Audit.HarvestTrace.iterate Pulse.steps:2 @HAdd.hAdd:Nat(instHAdd,_,_)
Audit.HarvestTrace.numbering Pulse.ref:0 Harvest.Slot.mk(_,_,_,_,Harvest.Code.numbering._proof_4(_,_,_,_,_),Harvest.Code.numbering._proof_5(_,_,_,_,_),Harvest.Code.numbering._proof_6(_,_,_),Harvest.Code.numbering._proof_7(_,_,_))
Audit.HarvestTrace.numbering Pulse.ref:0 Harvest.Slot.mk(_,_,_,_,Harvest.Code.numbering._proof_4(_,_,_,_,_),Harvest.Code.numbering._proof_5(_,_,_,_,_),Harvest.Code.numbering._proof_6(_,_,_),Harvest.Code.numbering._proof_7(_,_,_))
Audit.HarvestTrace.numbering Pulse.ref:0 Harvest.Slot.mk(_,_,_,_,Harvest.Code.numbering._proof_4(_,_,_,_,_),Harvest.Code.numbering._proof_5(_,_,_,_,_),Harvest.Code.numbering._proof_6(_,_,_),Harvest.Code.numbering._proof_7(_,_,_))
Audit.HarvestTrace.publish Pulse.put:1 Fin.succ(_)
Audit.HarvestTrace.publish Pulse.put:1 Fin.succ(_)
Audit.HarvestTrace.publish Pulse.put:1 Fin.succ(_)
Audit.ListingErase.assemble Pulse.tab:0 Audit.ListingErase.addressAxis(_,_)
Audit.ListingErase.assemble Pulse.tab:0 Audit.ListingErase.addressAxis(_,_)
Audit.ListingErase.interpret Pulse.invoke:0 #MM.Result.mk(.Steps.Evaluation.value(Steps.runMicro(_,_)),List.length(.Steps.Evaluation.events(Steps.runMicro(_,_))))
Audit.ListingErase.routes Pulse.invoke:0 Gliding.Convoy.perform(Tier.Emit.ordinal(_),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Audit.ListingErase.routes Pulse.invoke:0 Gliding.Ruler.quoteAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),_,_)
Audit.ListingErase.routes Pulse.invoke:0 Gliding.Ruler.raiseAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Audit.ListingErase.routes Pulse.invoke:0 Gliding.Ship.quote(Tier.Emit.ordinal(_),Global.both(_,_),_,_)
Audit.MarkedTrace.configured Pulse.ref:0 Global.Marked.change(_,_,_,_,_)
Audit.MarkedTrace.configured Pulse.ref:0 Global.Marked.move(_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.change(_,_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.change(_,_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.change(_,_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.move(_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.move(_,_,_,_)
Audit.MarkedTrace.positive Pulse.ref:0 Global.Marked.move(_,_,_,_)
ClosedActions.enter Pulse.invoke:0 #MM.Result.mk(.MM.Result.value(apply#0(_)),@HAdd.hAdd:Nat(instHAdd,clock:Pulse.time(_),clock:MM.Result.cost(apply#0(_))))
ClosedActions.program Pulse.invoke:0 ClosedActions.runs(_,_,_,_,_,_,_,_,_,_)
ClosedActions.program Pulse.invoke:0 Gliding.Weak.phase(_,_,LDMI.Axis.indices(_))
ClosedActions.reorient Pulse.invoke:0 ClosedCapsule.direction(_,_,ClosedActions.act._proof_1,_,_,_,_)
ClosedActions.two Pulse.fst:0 .Pulse.val(ClosedActions.program(_,_,_,_,_,_,_,_))
ClosedPricing.initial Pulse.invoke:0 #MM.Result.mk(Prod.mk(_,Tier.Balance.Groups.mk(_,.Pulse.val(Pulse.tab(_,lambda(Pulse.ref(_)))))),@HAdd.hAdd:Nat(instHAdd,@HAdd.hAdd:Nat(instHAdd,List.length(ClosedPricing.groupRead),clock:Pulse.time(Pulse.tab(_,lambda(Pulse.ref(_))))),List.length(ClosedPricing.groupWrite)))
ClosedPricing.run Pulse.ref:0 Tier.Bin.owner(_)
ClosedPricing.solve Pulse.minus:0 @HAdd.hAdd:Nat(instHAdd,_,_)
ClosedPricing.sweep Pulse.walk:1 .Prod.fst(.Steps.Evaluation.value(ClosedPricing.setup(_,.MM.Result.value(ClosedPricing.copy(_,_)),_,_)))
ClosedPricing.sweep Pulse.walk:2 .Prod.snd(.Steps.Evaluation.value(ClosedPricing.setup(_,.MM.Result.value(ClosedPricing.copy(_,_)),_,_)))
Movement.choose Pulse.invoke:0 #MM.Result.mk(.Pulse.val(ite(Eq(.Steps.Evaluation.value(Movement.threshold(_,_)),_),apply#2(Unit.unit),apply#1(Unit.unit))),@HAdd.hAdd:Nat(instHAdd,List.length(.Steps.Evaluation.events(Movement.threshold(_,_))),clock:Pulse.time(ite(Eq(.Steps.Evaluation.value(Movement.threshold(_,_)),_),apply#2(Unit.unit),apply#1(Unit.unit)))))
Movement.table Pulse.invoke:0 ClosedCapsule.onFin(_,_,Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Movement.table Pulse.invoke:0 ClosedCapsule.quote(Tier.Emit.ordinal(_),Global.both(_,_),_,_)
Movement.table Pulse.invoke:0 Movement.Log.result(Movement.quoteAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),_,_))
Movement.table Pulse.invoke:0 Movement.Log.result(Movement.raiseAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_))
Roster.table Pulse.invoke:0 Gliding.Convoy.perform(Tier.Emit.ordinal(_),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Roster.table Pulse.invoke:0 Gliding.Ruler.quoteAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),_,_)
Roster.table Pulse.invoke:0 Gliding.Ruler.raiseAll(Tier.Emit.ordinal(_),Tier.Emit.ordinal(Numeric.Entry.Code.width(_,_)),Global.both(_,_),Global.terminal(Global.Geometry.vertex_pos(_),_),_,_)
Roster.table Pulse.invoke:0 Gliding.Ship.quote(Tier.Emit.ordinal(_),Global.both(_,_),_,_)
ServiceSteps.work Pulse.invoke:0 ClosedCapsule.onFin(_,_,Global.both(_,_),ServiceSteps.Setup.seed(_),_,_)
ServiceSteps.work Pulse.invoke:0 ClosedCapsule.quote(Tier.Emit.ordinal(_),Global.both(_,_),_,_)
"#

/-- Every new site must appear in the statement of a checked theorem. -/
private def extendedWitnesses : Array (Name × Name) := #[
  (``FastLDMI.Audit.DemandTrace.dispatch, ``FastLDMI.Audit.DemandTrace.dispatch_paid),
  (``FastLDMI.Audit.DemandTrace.query, ``FastLDMI.Audit.DemandTrace.query_calls),
  (``FastLDMI.Audit.DemandTrace.take, ``FastLDMI.Audit.DemandTrace.take_hit),
  (``FastLDMI.Audit.HarvestTrace.advance, ``FastLDMI.Audit.Operands.Service.advance_exact),
  (``FastLDMI.Audit.HarvestTrace.extract, ``FastLDMI.Audit.Operands.Service.extract_exact),
  (``FastLDMI.Audit.HarvestTrace.history, ``FastLDMI.Audit.Operands.Service.history_exact),
  (``FastLDMI.Audit.HarvestTrace.iterate, ``FastLDMI.Audit.Operands.Service.iterate_exact),
  (``FastLDMI.Audit.HarvestTrace.numbering, ``FastLDMI.Audit.Operands.Service.numbering_exact),
  (``FastLDMI.Audit.HarvestTrace.publish, ``FastLDMI.Audit.Operands.Service.publish_exact),
  (``FastLDMI.Audit.ListingErase.assemble, ``FastLDMI.Audit.ListingErase.assemble_eq),
  (``FastLDMI.Audit.ListingErase.interpret, ``FastLDMI.Audit.ListingErase.interpret_eq),
  (``FastLDMI.Audit.ListingErase.routes, ``FastLDMI.Audit.ListingErase.routes_eq),
  (``FastLDMI.Audit.MarkedTrace.configured, ``FastLDMI.Audit.MarkedTrace.configured_order),
  (``FastLDMI.Audit.MarkedTrace.positive, ``FastLDMI.Audit.MarkedTrace.positive_order),
  (``FastLDMI.ClosedActions.enter, ``FastLDMI.Audit.Operands.Service.enter_exact),
  (``FastLDMI.ClosedActions.program, ``FastLDMI.ClosedActions.program_eq),
  (``FastLDMI.ClosedActions.reorient, ``FastLDMI.ClosedActions.reorient_eq),
  (``FastLDMI.ClosedActions.two, ``FastLDMI.ClosedActions.two_eq),
  (``FastLDMI.ClosedPricing.initial, ``FastLDMI.Audit.Operands.Service.group_exact),
  (``FastLDMI.ClosedPricing.run, ``FastLDMI.ClosedPricing.run_eq),
  (``FastLDMI.ClosedPricing.solve, ``FastLDMI.ClosedPricing.solve_eq),
  (``FastLDMI.ClosedPricing.sweep, ``FastLDMI.ClosedPricing.sweep_eq),
  (``FastLDMI.Movement.choose, ``FastLDMI.Audit.Operands.Service.choose_exact),
  (``FastLDMI.Movement.table, ``FastLDMI.Movement.coverage),
  (``FastLDMI.Roster.table, ``FastLDMI.Roster.mounted),
  (``FastLDMI.ServiceSteps.work, ``FastLDMI.ServiceSteps.execute_paid)]

/- Negative controls exercise the syntax inspection on pure expressions.
These declarations are intentionally outside all program roots. -/
namespace Controls

structure Code where
  eval : ℕ → ℕ

def supplied (f : ℕ → ℕ) (i : ℕ) := f i
def underField (f : ℕ → ℕ × ℕ) (i : ℕ) := (f i).1
def overField (p : Code) (i : ℕ) := p.eval i
def inRecord (f : ℕ → ℕ) (i : ℕ) :=
  let z := f i
  (i, z)
def select (l : List ℕ) := l.filter (fun i => 0 < i)
def compareLists (x y : List ℕ) := decide (x = y)
def justField (p : ℕ × ℕ) := p.1

partial def body (env : Environment) (d : Ctx) (e : Expr) : String :=
  match e with
  | .lam _ _ x _ => body env (.input::d) x
  | _ => skeleton env d e 24

end Controls

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [``Controls.supplied, ``Controls.underField, ``Controls.overField,
      ``Controls.inRecord, ``Controls.select, ``Controls.compareLists, ``Controls.justField] do
    let some (.defnInfo f) := env.find? n | throwError "Missing control {n}"
    let s := Controls.body env [] f.value
    let ok := s == "_" || repeated "Pulse.ref:0" s
    if ok != (n == ``Controls.justField) || s.contains "DEPTH" || s.contains "UNKNOWN" then
      throwError "Unexpected classification of {n}: {s}"
  unless roots.size == 18 && roots.toList.eraseDups.length == 18 do
    throwError "Expected 18 distinct program roots"
  for n in roots do
    let some (.defnInfo _) := env.find? n | throwError "Missing root definition {n}"
  let r := (gather env (roots.extract 0 6)).run {} |>.2
  for (n,h) in witnesses do
    unless r.seen.contains n do
      logError m!"Missing reachable definition {n}"
    let some (.thmInfo t) := env.find? h | throwError "Missing theorem {h}"
    unless t.type.getUsedConstants.contains n do
      logError m!"Check the statement of {h} for {n}"
  let mut expected := known
  for s in r.extra do
    if expected.contains s then
      expected := expected.erase s
    else
      logError m!"Unreviewed operand: {s}"
  for s in expected do
    logError m!"Expected occurrence missing: {s}"
  unless r.refs > 0 && r.partials > 0 && r.links > 0 && r.operands > r.refs do
    throwError "Incomplete traversal of program roots"
  -- Start the extension with the original visited set. The second
  -- multiset may not discharge a missing occurrence in the first one.
  let all := (gather env (roots.extract 6 roots.size)).run {r with extra := #[]} |>.2
  for (n,h) in extendedWitnesses do
    unless all.seen.contains n do
      logError m!"Missing reachable extension definition {n}"
    let some (.thmInfo t) := env.find? h | throwError "Missing theorem {h}"
    unless t.type.getUsedConstants.contains n do
      logError m!"Check the statement of {h} for {n}"
  let mut pending := (more.splitOn "\n").filter fun row => !row.isEmpty
  for s in all.extra do
    unless extendedWitnesses.any (fun p => s.startsWith (short p.1 ++ " ")) do
      logError m!"Missing witness for extension operand: {s}"
    if pending.contains s then
      pending := pending.erase s
    else
      logError m!"Unreviewed extension operand: {s}"
  for s in pending do
    logError m!"Expected extension occurrence missing: {s}"
  logInfo m!"Original six roots: {r.seen.toList.length} declarations, {r.operands} operands, {r.extra.size} site-specific entries."
  logInfo m!"All eighteen roots: {all.seen.toList.length} declarations, {all.operands} data operands."
  logInfo m!"Checked {all.refs} applications of Pulse.ref, {all.partials} partial uses, {all.links} links."
  logInfo m!"Compared {r.extra.size + all.extra.size} site-specific entries. Seven syntax controls passed."
  logInfo m!"Matched {witnesses.size + extendedWitnesses.size} downstream theorem statements."

end OperandAudit
