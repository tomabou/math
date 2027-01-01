import FastLDMI.CallAudit
import FastLDMI.Main
import FastLDMI.ServiceFees.Transfer
import Lean

/-!
# Accounting regression checks for the original and expanded interfaces

These diagnostics are not premises of any theorem. The name walk follows
definitions, inductive constructors and constructor types in the two
projects. It includes some specification parameters and does not traverse
proofs of theorems. In particular this is a syntactic check, not a substitute
for the scalar refinements and clock identities in the library.
-/

namespace RuntimeChecks
open Lean

def localName (n : Name) : Bool :=
  [`FastLDMI,`LDMI,`_private.FastLDMI,`_private.LDMI].any (·.isPrefixOf n)

def nested (n : Name) (ci : ConstantInfo) : Array Name :=
  if !localName n then #[] else
  match ci with
  | .defnInfo c => c.value.getUsedConstants
  | .opaqueInfo c => c.value.getUsedConstants
  | .inductInfo c => c.ctors.toArray
  | .ctorInfo c => c.type.getUsedConstants
  | _ => #[]

def isPulseMk (n : Name) : Bool :=
  match n with
  | .str (.str (.str _ "FastLDMI") "Pulse") "mk" => true
  | _ => false

def isTickMk (n : Name) : Bool :=
  match n with
  | .str (.str (.str (.str _ "FastLDMI") "Spoke") "Tick") "mk" => true
  | _ => false

def isMeter (n : Name) : Bool :=
  n == `FastLDMI.MM.Result.mk || n == `FastLDMI.Arms.Dag.Measured.mk ||
    n == `FastLDMI.Numeric.Dispatch.Value.mk || isPulseMk n || isTickMk n

def isRef (n : Name) : Bool := n == `FastLDMI.Pulse.ref

def budget := `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Registry.budget

/-- The only zero-time values are defaults or empty components of
a larger, metered call. The terminal reply test is included by
`Hardware.gatherReports_exact`. The virtual port carries no numeric
table. Transfer to the concrete port is `Swift.physicalReader_online`. -/
def emptyComponent (site value : Name) : Bool :=
  let base := `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
  (site == base ++ `replies && value == `List.nil) ||
  ((site == base ++ `Backend.virtual || site == base ++ `Port.localCache) &&
    value == `Unit.unit) ||
  ((site == `FastLDMI.Dune.empty || site == `FastLDMI.Brook.empty) && value == `List.nil) ||
  (site.toString.endsWith ".FastLDMI.Pulse.result" &&
    (`_private.FastLDMI.Pulse.Task).isPrefixOf site && value == `argument)

/-- Non-constructor, non-projection heads used for loading a handle,
passing a fixed control object or closing a procedure over its arguments.
An unfamiliar head needs review even if it is not a known bulk operator. -/
def approvedHeads : List Name :=
  [`argument, `closure, `projection, `literal, `Fin.last, `Fin.castSucc, `Fin.castAdd,
   `Function.comp, `Equiv.symm, `Sum.elim, `Nat.cast, `List.length, `List.isEmpty,
   `LDMI.Axis.indices, `LDMI.Axis.len, `FastLDMI.OrderTape.paired,
   `FastLDMI.Tier.Install.View.value, `FastLDMI.Pulse.Unary.apply,
   `FastLDMI.Lagoon.frame, `FastLDMI.Lagoon.draw, `FastLDMI.TS2.Launch.main,
   `FastLDMI.Tier.Tiny.setB, `FastLDMI.Global.Press.run, `FastLDMI.Global.Press.core,
   `FastLDMI.Global.Marked.change, `FastLDMI.Global.Marked.move,
   `FastLDMI.Tier.Bin.read, `FastLDMI.Tier.Bin.under, `FastLDMI.Tier.Bin.owner,
   `FastLDMI.TS2.Loom.built, `FastLDMI.Tier.Stream.left, `FastLDMI.Brook.support,
   `FastLDMI.Egret.evaluate, `FastLDMI.Egret.recover, `FastLDMI.Egret.dispatch,
   `FastLDMI.Platter.touch, `FastLDMI.TS2.Ambient.Layout.bits,
   `FastLDMI.Scaling.Mark.restart, `FastLDMI.Tier.Weak.compose,
   `FastLDMI.River.sheet, `FastLDMI.Weir.combine, `FastLDMI.Rack.Line.contents,
   `FastLDMI.Arbor.unpack]

def headerSite (n : Name) : Bool :=
  [`FastLDMI.Global.Feed.pass, `FastLDMI.Global.Feed.array, `FastLDMI.Global.Slate.fromList,
    `FastLDMI.Rack.build, `FastLDMI.TS2.Chip.freeze].contains n

structure Report where
  second : Bool := false
  sites : NameSet := {}
  seen : NameSet := {}
  checks : Nat := 0
  parts : Nat := 0
  pieceNames : NameSet := {}
  refs : Nat := 0
  scalarArgs : Nat := 0
  copied : NameSet := {}
  priority : Nat := 0
  decisions : Nat := 0
  headers : Nat := 0
  settles : Nat := 0
  calls : NameSet := {}
  bad : Array (Name × Name) := #[]
  review : NameSet := {}
  comparisons : NameSet := {}
  deriving Inhabited

abbrev Scan := ReaderT Environment (StateM Report)
abbrev Locals := List Name

def head (e : Expr) (d : Locals) : Name :=
  match e.consumeMData.getAppFn with
  | .const n _ => n
  | .bvar i => d[i]?.getD `argument
  | .lam .. => `closure
  | .lit .. => `literal
  | .proj .. => `projection
  | _ => `other

def problem (site why : Name) : Scan Unit :=
  modify fun s => { s with bad := s.bad.push (site,why) }

def clock (site : Name) (d : Locals) (value t : Expr) : Scan Unit := do
  modify fun s => { s with checks := s.checks + 1 }
  let c := head t d
  if c == `argument then problem site `externalPrice
  if c == `HSub.hSub then
    if site != budget then problem site `unregisteredSubtraction
    modify fun s => { s with settles := s.settles + 1 }
  if t.isAppOfArity `OfNat.ofNat 3 then
    if t.getAppArgs[1]?.bind Expr.rawNatLit? == some 0 && !emptyComponent site (head value d) then
      problem site `zeroCharge

def reference (site : Name) (d : Locals) (v : Expr) : Scan Unit := do
  modify fun s => { s with refs := s.refs + 1 }
  let c := head v d
  if c == `List.length then
    if !headerSite site then problem site `uncheckedLength
    modify fun s => { s with headers := s.headers + 1 }
  if [`List.foldl, `List.foldr, `List.map, `List.filter, `List.reverse, `List.append,
      `List.toFinset, `List.get, `List.get?, `List.getD, `List.zip, `List.mergeSort,
      `Finset.sum, `Finset.prod, `Finset.card, `Finset.image, `Finset.filter, `Finset.toList,
      `Finset.biUnion, `Finset.erase, `Finset.sort, `Finset.max', `Finset.min',
      `Array.extract, `Array.map, `Array.ofFn, `Vector.ofFn, `Fintype.equivFin,
      `Matrix.det, `Matrix.mul, `HAppend.hAppend, `Union.union, `Inter.inter, `SDiff.sdiff,
      `Function.update, `Real.log, `Nat.sqrt, `Nat.log, `Nat.log2].contains c then
    problem site c
  if c == `closure &&
      !([`FastLDMI.Global.Press.ranking, `FastLDMI.Global.Slate.emptyRow].contains site) then
    problem site `unexpectedClosure
  if c == `HMul.hMul && site != `FastLDMI.Platter.times then problem site `multiplication
  if c == `HAdd.hAdd && site != `FastLDMI.TS2.Planner.emitTree then problem site `addition
  let env ← read
  let ctor := match env.find? c with | some (.ctorInfo _) => true | _ => false
  if !ctor && !env.isProjectionFn c then
    modify fun s => { s with review := s.review.insert c }
    if !approvedHeads.contains c then problem site c

/-- Check explicit comparisons at Boolean tests and conditional branches,
including conjunctions. The one list comparison reads a tag. The inclusion
test used as a specification is implemented by Matoya's scan. -/
partial def comparison (site : Name) (p : Expr) : Scan Unit := do
  let some m := p.getAppFn.constName? | return
  if [`And,`Or,`Not].contains m then
    for a in p.getAppArgs do comparison site a
    return
  unless [`Eq, `Ne, `LE.le, `LT.lt, `HasSubset.Subset].contains m do return
  let some t := p.getAppArgs[0]? | return
  let k := t.getAppFn.constName?.getD Name.anonymous
  if [`List,`Array,`Vector,`Matrix,`Finset,`Set].contains k || t.isForall then
    let nilTest := k == `List && m == `Ne && p.getAppArgs[2]?.any (·.isAppOf `List.nil) &&
      site == `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.splitRank
    let included := k == `Finset && m == `HasSubset.Subset &&
      [`FastLDMI.Reduction.Padding.decode,
        `FastLDMI.Reduction.Padding.Edit.Shape.postprocess].contains site
    if !nilTest && !included then problem site `bulkComparison
    modify fun s => { s with comparisons := s.comparisons.insert site }

def decision (m : Name) : Bool := [`Decidable.decide,`ite,`dite].contains m

/- Local use of the projections of time monads. These checks follow
let bindings and explicit term arguments, including occurrences inside
a constructor. They do not infer resource bounds from syntax. -/

def scalar (n : Name) : Bool :=
  match n with
  | .str (.str (.str .anonymous "FastLDMI") "Pulse") op =>
    ["ref","join","test","fst","snd","read","put","bit","equal","intLT","intLE",
     "intAdd","intSub","intNeg","intEq","plus","minus","lt","le","low","xor","fadd",
     "fsub","fmul","fneg","fzero","finv","parity","cons","restrict"].contains op
  | _ => false

def clockName (n : Name) : Bool :=
  [`FastLDMI.Pulse.time,`FastLDMI.Spoke.Tick.time,`FastLDMI.MM.Result.cost,
   `FastLDMI.Arms.Dag.Measured.time,`FastLDMI.Numeric.Dispatch.Value.ticks,
   `LDMI.Counted.time].contains n

def clockProjection (n : Name) (i : Nat) : Bool :=
  i == 1 && [`FastLDMI.Pulse,`FastLDMI.Spoke.Tick,`FastLDMI.MM.Result,
    `FastLDMI.Arms.Dag.Measured,`FastLDMI.Numeric.Dispatch.Value,`LDMI.Counted].contains n

def bulk (n : Name) : Bool :=
  [`List.foldl,`List.foldr,`List.map,`List.filter,`List.reverse,`List.append,
   `List.toFinset,`List.get,`List.get?,`List.getD,`List.zip,`List.mergeSort,
   `List.take,`List.drop,`List.range,`List.range',`List.finRange,`List.idxOf,`List.replicate,
   `Finset.sum,`Finset.prod,`Finset.card,`Finset.image,`Finset.filter,`Finset.toList,
   `Finset.biUnion,`Finset.erase,`Finset.sort,`Finset.max',`Finset.min',
   `Array.extract,`Array.map,`Array.ofFn,`Vector.ofFn,`Fintype.equivFin,
   `Matrix.det,`Matrix.mul,`HAppend.hAppend,`Union.union,`Inter.inter,`SDiff.sdiff,
   `Function.update,`Real.log,`Nat.sqrt,`Nat.log,`Nat.log2].contains n

structure Track where
  time : Bool := false
  length : Bool := false
  range : Bool := false
  heavy : Option Name := none
  deriving Inhabited

def Track.join (a b : Track) : Track :=
  ⟨a.time || b.time, a.length || b.length, a.range || b.range, a.heavy.or b.heavy⟩

def flag (n : Name) : Track :=
  ⟨clockName n, n == `List.length, n == `List.finRange,
    if bulk n && n != `List.finRange then some n else none⟩

def headerGuard (n : Name) : Bool :=
  [`FastLDMI.TS2.Loom.emit,`FastLDMI.TS2.Loom.scope,`FastLDMI.TS2.Planner.items].contains n

def operand (site op : Name) (f : Track) : Scan Unit := do
  modify fun r => {r with scalarArgs := r.scalarArgs + 1}
  if f.time then problem site `clockAsOperand
  if f.length then
    if op == `FastLDMI.Pulse.restrict && headerGuard site then
      modify fun r => {r with copied := r.copied.insert site}
    else if !isRef op || !headerSite site then
      problem site `lengthAsOperand
  if f.range then
    if op == `FastLDMI.Pulse.cons && site == `FastLDMI.Prefer.choose then
      modify fun r => {r with priority := r.priority + 1}
    else problem site `rangeAsOperand
  if let some k := f.heavy then problem site k

/-- Follow local value dependencies. Constructor costs are checked
separately. The value in an observed pair is independent of its clock
unless the program explicitly reads that clock. -/
partial def flows (site : Name) (d : List Track) (e : Expr) : Scan Track := do
  match e with
  | .bvar i => return d[i]?.getD {}
  | .const n _ => return flag n
  | .mdata _ b => flows site d b
  | .proj n i b => return (← flows site d b).join {time := clockProjection n i}
  | .letE _ _ x b _ =>
    let v ← flows site d x
    flows site (v::d) b
  | .lam _ _ b _ => flows site ({}::d) b
  | .app .. =>
    let f := e.getAppFn
    let a := e.getAppArgs
    let n := f.constName?.getD Name.anonymous
    let mut r ← flows site d f
    let mut t := ((← read).find? n).map ConstantInfo.type
    let mut count := 0
    let mut data : Track := {}
    for i in [:a.size] do
      let x ← flows site d a[i]!
      let explicit : Bool := match t with
        | some (.forallE _ _ _ info) => info == .default
        | _ => true
      t := match t with
        | some (.forallE _ _ b _) => some b
        | _ => none
      if explicit then
        r := r.join x
        if scalar n && (n != `FastLDMI.Pulse.test || count == 0) then operand site n x
        count := count + 1
      if i == 1 then data := x
      if decision n && i == (if n == `Decidable.decide then 0 else 1) then
        modify fun s => {s with decisions := s.decisions + 1}
        if x.time then problem site `clockAsGuard
    if isMeter n && a.size == 3 then
      if data.time then problem site `clockAsReturnValue
      return data
    return r
  | _ => return {}

partial def scan (site : Name) (d : Locals) (e : Expr) : Scan Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let a := e.getAppArgs
    if let some n := f.constName? then
      if decision n then
        if let some p := a[if n == `Decidable.decide then 0 else 1]? then comparison site p
      if isMeter n && a.size == 3 then clock site d a[1]! a[2]!
      if isRef n && a.size == 2 then reference site d a[1]!
    else scan site d f
    for x in a do scan site d x
  | .lam _ _ b _ => scan site (`argument :: d) b
  | .letE _ _ x b _ =>
    scan site d x
    scan site (head x d :: d) b
  | .proj _ _ x | .mdata _ x => scan site d x
  | _ => pure ()

/-- A lexical environment records the definition of a local alias at its
original binding depth. Parameters have no definition. -/
abbrev Bindings := List (Option Expr)

partial def priceParts (d : Bindings) (e : Expr) (product : Bool := false) : List (Name × Nat) :=
  let e := e.consumeMData
  match e with
  | .bvar i =>
    match d[i]? with
    | some (some v) => priceParts (d.drop (i+1)) v product
    | _ => [(if product then `multiplicity else `parameter,i)]
  | .lit (.natVal n) => [(`literal,n)]
  | .letE _ _ v b _ => priceParts (some v::d) b product
  | _ =>
    let f := e.getAppFn.consumeMData
    let a := e.getAppArgs
    if let some n := f.constName? then
      if (n == `HAdd.hAdd && a.size == 6) || (n == `Nat.add && a.size == 2) then
        priceParts d a[a.size-2]! product ++ priceParts d a[a.size-1]! product
      else if n == `HMul.hMul && a.size == 6 then
        [(`HMul.hMul,6)] ++ priceParts d a[4]! true ++ priceParts d a[5]! true
      else if n == `ite && a.size == 5 then
        [(`ite,5)] ++ priceParts d a[3]! product ++ priceParts d a[4]! product
      else if n == `OfNat.ofNat && a.size == 3 then
        match a[1]!.rawNatLit? with
        | some v => [(`literal,v)]
        | none => [(`badLiteral,0)]
      else [(n,a.size)]
    else [(`unresolved,a.size)]

partial def feeCases (d : Bindings) (e : Expr) : Array (Name × Nat) :=
  match e with
  | .app .. =>
    let f := e.getAppFn.consumeMData
    let a := e.getAppArgs
    let g := if let some n := f.constName? then
                if isMeter n then
                  if a.size == 3 then (priceParts d a[2]!).toArray
                  else #[(`arity,a.size)]
                else #[]
              else feeCases d f
    a.foldl (fun r v => r ++ feeCases d v) g
  | .const n _ => if isMeter n then #[(`arity,0)] else #[]
  | .letE _ _ v b _ => feeCases d v ++ feeCases (some v :: d) b
  | .lam _ _ b _ => feeCases (none::d) b
  | .proj _ _ a | .mdata _ a => feeCases d a
  | _ => #[]

/-- Top-level summands, product factors and alternative charges of
the installed time computations. We record a name together with the
number of actual arguments at that use, counting implicit arguments.
The syntax check complements the mathematical proofs of each loop. -/
def knownPieces : List (Name × Nat) :=
  [(`FastLDMI.Arms.DNS.Cells.fuseFee, 0),
   (`FastLDMI.Arms.DNS.Search.tick, 0),
   (`FastLDMI.Arms.DNS.Seg.overhead, 0),
   (`FastLDMI.Arms.DNS.Seg.rootFee, 0),
   (`FastLDMI.Arms.DNS.addStep, 0),
   (`FastLDMI.Arms.DNS.discardFee, 0),
   (`FastLDMI.Arms.DNS.equalFee, 0),
   (`FastLDMI.Arms.DNS.pulseFee, 0),
   (`FastLDMI.Arms.DNS.trialFee, 0),
   (`FastLDMI.Arms.DNS.waveStep, 0),
   (`FastLDMI.Arms.Dag.Measured.time, 2),
   (`FastLDMI.Arms.Dag.Work, 3),
   (`FastLDMI.Arms.Dag.steps, 1),
   (`FastLDMI.Arms.TF.emitCost, 2),
   (`FastLDMI.Arms.TJ.BuildMany.fees, 7),
   (`FastLDMI.Arms.TJ.Cull.Trail.splitSteps, 0),
   (`FastLDMI.Arms.TJ.Cull.Trail.terminalSteps, 0),
   (`FastLDMI.Arms.TJ.Cull.branchCost, 0),
   (`FastLDMI.Arms.TJ.Cull.tapCost, 0),
   (`FastLDMI.Arms.TJ.Loom.mount, 3),
   (`FastLDMI.Blocking.Emit.Wire.time, 8),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.arith1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.askTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.backPath, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.beginDuel, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.callWith, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.descendPath, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.destination, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.drain, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.fetch1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.fields, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.finishHere, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.formNode, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.formPlan, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.giveTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.haltTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.hasWon, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.lowerRead, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.pair2, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.pass1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.produce, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.push1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.readNode, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.resumeHere, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.returnArgs, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.sendArgs, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.spent, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.startFork, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.startProxy, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.store1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.storeFields, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.takeTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.test1, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.tokenRead, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.turnRight, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control.waitingTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord.addressCost, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Credit.settled, 3),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Domain.levels, 2),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Domain.width, 2),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Rig.fee, 10),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.dispatchTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.flatOps, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.itemTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.sideOps, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.spawnFee, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.verifyOps, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Parcel.walkTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Sensor.sendTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.closeBuffers, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.inTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.installCost, 10),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.outTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Station.receiptCost, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.directKey, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.directRow, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.invoiceTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.localOps, 3),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.replaceCost, 1),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.scanCost, 2),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Program.time, 15),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Receipt.time, 6),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Setup.bootOps, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.checkTime, 5),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.indexBudgetTime, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.messageTime, 2),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.preparation, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.searchDone, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.searchSetup, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.searchStep, 0),
   (`FastLDMI.Blocking.Sparse.levels, 1),
   (`FastLDMI.Blocking.Tree.BandInput.Swift.cpuTime, 10),
   (`FastLDMI.DTree.Index.len, 2),
   (`FastLDMI.DTree.Root.cellFee, 0),
   (`FastLDMI.DTree.Root.inSetSteps, 0),
   (`FastLDMI.DTree.Root.selectionSteps, 0),
   (`FastLDMI.DTree.Tag.contactSteps, 0),
   (`FastLDMI.HI.Code.Plan.time, 16),
   (`FastLDMI.HI.Code.time, 14),
   (`FastLDMI.MM.Result.cost, 2),
   (`FastLDMI.MM.visits, 3),
   (`FastLDMI.Micro.Code.time, 9),
   (`FastLDMI.Numeric.Dispatch.Value.ticks, 2),
   (`FastLDMI.Numeric.Machine.Prog.time, 5),
   (`FastLDMI.Odd.checkCost, 0),
   (`FastLDMI.Odd.progressCost, 0),
   (`FastLDMI.Pulse.time, 2),
   (`FastLDMI.Scan.Machine.Code.time, 12),
   (`FastLDMI.Scan.Machine.Code.visits, 3),
   (`FastLDMI.Spoke.Tick.time, 2),
   (`FastLDMI.TS2.Fetch.copied, 1),
   (`Finset.card, 2),
   (`Finset.sum, 5),
   (`Fintype.card, 2),
   (`HMul.hMul, 6),
   (`HSub.hSub, 6),
   (`LDMI.Axis.len, 2),
   (`List.length, 2),
   (`ite, 5)]

/-- A standalone price parameter is used only in four local helpers.
Their fee-free variants use state and instructions. See DNSClock.lean. -/
def forwarded : List (Name × Nat) :=
  [(`FastLDMI.Arms.DNS.Search.run, 1),
   (`FastLDMI.Arms.DNS.Seg.finish, 2),
   (`FastLDMI.Arms.DNS.Seg.repair, 1),
   (`FastLDMI.Arms.DNS.Seg.standby, 0)]

/-- Multiplicities taken from the local context after expanding lets.
The integer is the de Bruijn index of the bound variable at this site. -/
def repetitions : List (Name × Nat) :=
  [(`FastLDMI.Arms.TJ.BuildMany.panel, 3),
   (`FastLDMI.Arms.TJ.Coat.blankTable, 1),
   (`FastLDMI.Arms.TJ.Gather.locate, 4),
   (`FastLDMI.Blocking.Regions.Print.typeset, 19),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Report.test, 0),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation.lane, 1),
   (`FastLDMI.Blocking.Tree.Tier.Latch.clip, 4),
   (`FastLDMI.Blocking.Tree.Tier.Sweep.solo, 11)]

def largeConstants : List (Name × Nat) :=
  [(`FastLDMI.Blocking.Fixed.search, 30),
   (`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Row.loadPages, 32),
   (`FastLDMI.Blocking.Tree.BandInput.Swift.physicalValue, 200),
   (`FastLDMI.Gliding.Relay.choose, 38),
   (`FastLDMI.Gliding.Relay.makeTrace, 22)]

/-- Each entry is the entire ordered output of `feeCases` at a newly reached
definition. The markers `r`, `p`, `l` denote result cost, pulse time and length.
Only the second pass may use this list. See Cost24.md for the cost identities. -/
def additional : List (Name × Array (Name × Nat)) :=
  let r := (``FastLDMI.MM.Result.cost, 2)
  let p := (``FastLDMI.Pulse.time, 2)
  let l := (``List.length, 2)
  let lit := fun (k : Nat) => (`literal,k)
  [(``FastLDMI.Audit.ListingErase.interpret, #[l]),
   (``FastLDMI.ClosedActions.batch, #[r, r, r, lit 23, l, lit 50]),
   (``FastLDMI.ClosedActions.bill, #[p]),
   (``FastLDMI.ClosedActions.bySize, #[r, r, lit 15, l]),
   (``FastLDMI.ClosedActions.chain, #[p, lit 1, r]),
   (``FastLDMI.ClosedActions.enter, #[p, r]),
   (``FastLDMI.ClosedActions.execute, #[lit 5, r, r]),
   (``FastLDMI.ClosedActions.next, #[r, lit 1, r]),
   (``FastLDMI.ClosedActions.runs, #[r, lit 12, l, r, r, lit 54, l, r, lit 56, l]),
   (``FastLDMI.ClosedActions.two, #[p, lit 1, p, lit 1, p, lit 1, l]),
   (``FastLDMI.ClosedActions.update, #[l, r, l, r, l]),
   (``FastLDMI.ClosedCapsule.ask, #[p, r, lit 4, p, r, r, lit 64]),
   (``FastLDMI.ClosedCapsule.attach, #[r, r, lit 60, lit 5]),
   (``FastLDMI.ClosedCapsule.bottom, #[r, r, lit 34]),
   (``FastLDMI.ClosedCapsule.castBlock, #[r, r, lit 10]),
   (``FastLDMI.ClosedCapsule.compute, #[lit 5, lit 5, r, r, r]),
   (``FastLDMI.ClosedCapsule.descend, #[r, r, r, lit 60]),
   (``FastLDMI.ClosedCapsule.direction, #[r, r, r, lit 40]),
   (``FastLDMI.ClosedCapsule.discharge, #[r, l, lit 14]),
   (``FastLDMI.ClosedCapsule.dispatch, #[r, p, lit 35, l]),
   (``FastLDMI.ClosedCapsule.down, #[lit 3, (``FastLDMI.WindowSteps.Trace.cost, 2), r, r]),
   (``FastLDMI.ClosedCapsule.fill, #[lit 3, r, r, lit 20]),
   (``FastLDMI.ClosedCapsule.finish, #[r, p, lit 23, l]),
   (``FastLDMI.ClosedCapsule.launch, #[r, r, r, r, p, r, r, lit 96]),
   (``FastLDMI.ClosedCapsule.layer, #[r, r, r, lit 49]),
   (``FastLDMI.ClosedCapsule.long, #[r, r, r, lit 60]),
   (``FastLDMI.ClosedCapsule.longRun, #[r, r, r, r, lit 60]),
   (``FastLDMI.ClosedCapsule.matrix, #[r, r, r, r, lit 30]),
   (``FastLDMI.ClosedCapsule.onFin, #[r, r, p, lit 100]),
   (``FastLDMI.ClosedCapsule.openAt, #[lit 1]),
   (``FastLDMI.ClosedCapsule.passMiddle, #[r, lit 1, p]),
   (``FastLDMI.ClosedCapsule.passSide, #[lit 5, r, r]),
   (``FastLDMI.ClosedCapsule.play, #[lit 1, r]),
   (``FastLDMI.ClosedCapsule.quote, #[r, lit 64]),
   (``FastLDMI.ClosedCapsule.sample, #[r, lit 64]),
   (``FastLDMI.ClosedCapsule.settle, #[r, p, lit 30]),
   (``FastLDMI.ClosedCapsule.short, #[r, r, r, lit 60]),
   (``FastLDMI.ClosedCapsule.shortRun, #[r, r, r, r, lit 50]),
   (``FastLDMI.ClosedCapsule.stop, #[r, r, lit 25]),
   (``FastLDMI.ClosedCapsule.switch, #[r, r, lit 15]),
   (``FastLDMI.ClosedCapsule.terminal, #[r, lit 43, l]),
   (``FastLDMI.ClosedCapsule.travel, #[r, r, lit 75, l]),
   (``FastLDMI.ClosedCapsule.visit, #[lit 8, r, lit 16]),
   (``FastLDMI.ClosedCapsule.walk, #[lit 17]),
   (``FastLDMI.ClosedCapsule.weld, #[r, r, r, r, lit 50]),
   (``FastLDMI.ClosedPricing.copy, #[l, p, l, p, l, p, l, p, l]),
   (``FastLDMI.ClosedPricing.fused, #[l, r, l, r, l, p, l, l]),
   (``FastLDMI.ClosedPricing.initial, #[l, p, l]),
   (``FastLDMI.ClosedPricing.sweep, #[r, l, p]),
   (``FastLDMI.Movement.Log.result, #[(``FastLDMI.Movement.Log.bill, 10)]),
   (``FastLDMI.Movement.choose, #[l, p]),
   (``FastLDMI.Movement.perform, #[p]),
   (``FastLDMI.ServiceSteps.pulseResult, #[p]),
   (``FastLDMI.WindowSteps.Call.run, #[p, p])]

/-- The only new names are local to two result constructors. -/
def moreHeads : List (Name × Name × Nat) :=
  [(``FastLDMI.ClosedCapsule.down, ``FastLDMI.WindowSteps.Trace.cost, 2),
   (``FastLDMI.Movement.Log.result, ``FastLDMI.Movement.Log.bill, 10)]

def checkPiece (site op : Name) (k : Nat) : Scan Unit := do
  modify fun s => { s with parts := s.parts + 1 }
  let second := (← get).second
  if op == `literal then
    if k > 12 && !largeConstants.contains (site,k) then
      unless second && additional.any (fun a => a.1 == site && a.2.contains (op,k)) do
        problem site `unreviewedLiteral
    if k == 0 && !([ `List.nil, `Unit.unit, `argument ].any (emptyComponent site)) then
      problem site `zeroPart
  else if op == `parameter then
    if !forwarded.contains (site,k) then problem site `unreviewedParameter
  else if op == `multiplicity then
    if !repetitions.contains (site,k) then problem site `unreviewedFactor
  else
    unless knownPieces.contains (op,k) || (second && moreHeads.contains (site,op,k)) do
      problem site op
    if op == `HSub.hSub && site != budget then problem site `unregisteredSubtraction
    if op == `Finset.sum &&
      !([`FastLDMI.Arms.TF.setup, `FastLDMI.Arms.TJ.Loom.openSet].contains site) then
      problem site `unregisteredSum
    if op == `ite &&
      !([`FastLDMI.Blocking.Tree.Tier.Latch.scatter,
        `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation.transfer].contains site) then
      problem site `unregisteredBranch
    modify fun s => { s with pieceNames := s.pieceNames.insert op }

def checkExpression (n : Name) (e : Expr) : Scan Unit := do
  let charges := feeCases [] e
  if (← get).second then
    unless additional.contains (n,charges) do problem n `changedComponents
    modify fun s => { s with sites := s.sites.insert n }
  for (op,k) in charges do checkPiece n op k

partial def visit (n : Name) : Scan Unit := do
  if !localName n || (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let env ← read
  let some ci := env.find? n | return
  let names := nested n ci
  if names.contains `FastLDMI.Pulse.call then
    modify fun s => { s with calls := s.calls.insert n }
  if names.any isMeter then
    match ci with
    | .defnInfo c => checkExpression n c.value
    | .opaqueInfo c => checkExpression n c.value
    | _ => pure ()
  if names.any isPulseMk then
    let m := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
    if m != some `FastLDMI.Pulse.Core then problem n `privateConstructor
  if names.any isTickMk then
    let m := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
    if m != some `FastLDMI.Spoke.Tick then problem n `privateConstructor
  if names.any (fun u => isMeter u || isRef u || decision u) then
    if let .defnInfo c := ci then scan n [] c.value
  if names.any (fun u => isMeter u || scalar u || decision u) then
    if let .defnInfo c := ci then discard (flows n [] c.value)
  for u in names do visit u

def callLinks : Array (Name × Name) := #[
  (``FastLDMI.Cove.list, ``FastLDMI.Audit.Calls.cove_list),
  (``FastLDMI.Cove.leaf, ``FastLDMI.Audit.Calls.cove_leaf),
  (``FastLDMI.Reef.compile, ``FastLDMI.Audit.Calls.reef_compile),
  (``FastLDMI.Reef.recover, ``FastLDMI.Audit.Calls.reef_recover),
  (``FastLDMI.Dale.prepare, ``FastLDMI.Audit.Calls.dale_prepare),
  (``FastLDMI.Dune.plant, ``FastLDMI.Audit.Calls.dune_plant),
  (``FastLDMI.Brook.support, ``FastLDMI.Audit.Calls.brook_support),
  (``FastLDMI.Brook.compute, ``FastLDMI.Audit.Calls.brook_compute),
  (``FastLDMI.TS2.Flat.init, ``FastLDMI.Audit.Calls.flat_init),
  (``FastLDMI.TS2.Flat.fetch, ``FastLDMI.Audit.Calls.flat_fetch),
  (``FastLDMI.TS2.Flat.eval, ``FastLDMI.Audit.Calls.flat_eval),
  (``FastLDMI.TS2.Flat.pour, ``FastLDMI.Audit.Calls.flat_pour),
  (``FastLDMI.TS2.Strip.solve, ``FastLDMI.Audit.Calls.strip_solve),
  (``FastLDMI.TS2.Stitch.query, ``FastLDMI.Audit.Calls.stitch_query),
  (``FastLDMI.Platter.issue, ``FastLDMI.Audit.Calls.issue_link),
  (``FastLDMI.Platter.Concrete.issue, ``FastLDMI.Audit.Calls.issue_concrete),
  (``FastLDMI.Platter.query, ``FastLDMI.Audit.Calls.query_link),
  (``FastLDMI.Platter.Concrete.query, ``FastLDMI.Audit.Calls.query_concrete),
  (``FastLDMI.Audit.DemandTrace.dispatch, ``FastLDMI.Audit.DemandTrace.dispatch_paid)]

def original : Array Name := #[
  ``FastLDMI.Executes,
  ``FastLDMI.Evaluates,
  ``FastLDMI.Global.Program.Transcript.cost,
  ``FastLDMI.Operates,
  ``FastLDMI.operationCount,
  ``FastLDMI.Instructions]

def expanded : Array Name := #[
  ``FastLDMI.Saved.Runs,
  ``FastLDMI.Saved.price,
  ``FastLDMI.Recording.Records,
  ``FastLDMI.Recording.Bill,
  ``FastLDMI.Movement.Runs,
  ``FastLDMI.Movement.time,
  ``FastLDMI.ServiceSteps.Emits,
  ``FastLDMI.ServiceSteps.bill,
  ``FastLDMI.ServiceSteps.method,
  ``FastLDMI.ServiceSteps.namedBill,
  ``FastLDMI.ServiceSteps.primitives,
  ``FastLDMI.ServiceSteps.invocations]

/-- Preserve the original diagnostics, then extend the visited set in place. -/
def check (env : Environment) (names : Array Name) (init : Report) : Report :=
  ((names.forM visit).run env).run init |>.2

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let base := check env original {}
  let r := check env expanded {base with second := true}
  for n in original ++ expanded do
    unless (env.find? n).isSome && r.seen.contains n do throwError "Unvisited root {n}"
  unless original.size == 6 && expanded.size == 12 &&
      (original ++ expanded).toList.eraseDups.length == 18 do
    throwError "Missing or repeated interface"
  unless base.calls.toList.length == 18 && r.calls.toList.length == 19 do
    logError m!"Changed old or expanded procedure coverage"
  for (n,_) in callLinks do
    if (base.calls.contains n) == (n == ``FastLDMI.Audit.DemandTrace.dispatch) then
      logError m!"Changed original procedure site {n}"
  for (n,_) in knownPieces do
    unless base.pieceNames.contains n do logError m!"Stale original price component {n}"
  if base.scalarArgs == 0 || base.decisions == 0 || base.copied.toList.length != 3 ||
      base.priority != 1 || base.checks == 0 || base.refs == 0 || base.settles != 1 then
    throwError "Incomplete original traversal"
  unless additional.length == 54 && r.sites.toList.length == 54 &&
      r.parts == base.parts + 201 && r.checks == base.checks + 62 do
    logError m!"Changed coverage of additional constructors"
  for (n,_) in additional do
    unless r.sites.contains n do logError m!"Stale additional constructor {n}"
  for (n,f,k) in moreHeads do
    unless r.pieceNames.contains f && additional.any (fun a => a.1 == n && a.2.contains (f,k)) do
      logError m!"Stale additional price component {f} at {n}"
  logInfo m!"New sites {r.sites.toList.length}, constructors {r.checks-base.checks}, components {r.parts-base.parts}."
  logInfo m!"Original interfaces: {base.seen.toList.length} declarations, {base.checks} time constructors, {base.refs} explicit references, {base.parts} components."
  logInfo m!"Original scalar arguments {base.scalarArgs}, decisions {base.decisions}, length headers {base.headers}."
  for n in r.calls.toList do
    unless callLinks.any (fun g => g.fst == n) do
      logError m!"No finite-run witness for {n}"
  for (n,proofName) in callLinks do
    unless r.calls.contains n do
      logError m!"Unreachable procedure site {n}"
    let some ci := env.find? proofName | throwError "Missing witness {proofName}"
    let constants := ci.type.getUsedConstants
    unless constants.contains ``FastLDMI.Audit.Calls.Linked && constants.contains n do
      logError m!"Check the statement of {proofName} for {n}"
  logInfo m!"Inspected {r.seen.toList.length} declarations, {r.checks} time constructors, {r.refs} explicit references."
  logInfo m!"Checked {r.parts} price components with {r.pieceNames.toList.length} named heads."
  for (n,_) in knownPieces do
    unless r.pieceNames.contains n do logError m!"Stale price component {n}"
  logInfo m!"Length headers {r.headers}, potential settlements {r.settles}, procedure call sites {r.calls.toList.length}."
  logInfo m!"Followed {r.scalarArgs} scalar arguments, {r.decisions} decisions, {r.copied.toList.length} copied lengths and {r.priority} priority ranges."
  if r.scalarArgs == 0 || r.decisions == 0 || r.copied.toList.length != 3 || r.priority != 1 then
    throwError "Unexpected scalar call sites"
  if r.checks == 0 || r.refs == 0 || r.calls.isEmpty || r.settles != 1 then
    throwError "Incomplete traversal or changed accounting structure"
  logInfo m!"Reviewed {r.review.toList.length} other reference heads."
  logInfo m!"Explicit collection guards {r.comparisons.toList}"
  for (n,d) in r.bad do logError m!"Review {n} ({d})"

end RuntimeChecks
