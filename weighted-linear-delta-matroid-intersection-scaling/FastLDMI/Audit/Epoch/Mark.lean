import FastLDMI.Audit.Epoch.RenderExact
import FastLDMI.Audit.Epoch.Recorded

/-! Readback consults the recorded desk states a second time when
making stroke records. Use the physical interpreter here as well. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

namespace ReplayMarks
variable (r : LocalData I K) (M : I → I → K) (w : Zone I X K)

local notation "Ta" => ActiveTape X I K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "St" => Stroke I X K
local notation "Evt" => DeskEvent I X K
local notation "Pl" => List (Option I)
local notation "Cu" => Cursor I X K

def startMark (q : Tb) (m : Ta) : MM.Result (List St) :=
  let t := render r M (collectOpening w) (q,m)
  ⟨[startMessage t.value],callWith 2+t.cost+fields 7+3*test1+
    formNode 4+formNode 3+push1+produce 1⟩

def screenMark (m : Ta) : Fa → MM.Result (List St)
  | .root _ => ⟨[.wipe none],test1+formNode 0+formNode 1+push1+produce 1⟩
  | .inner l a =>
    let t := render r M (collectScreen w) (m,l,a)
    match t.value with
    | none => ⟨[.empty],readNode 2+callWith 3+t.cost+test1+formNode 0+push1+produce 1⟩
    | some _ => ⟨[.wipe t.value],readNode 2+callWith 3+t.cost+test1+formNode 1+push1+produce 1⟩

def splitMark (q : Tb) (m : Ta) (k : I) : Fa → MM.Result (List St)
  | .root j =>
    let t := render r M (topBits w) ((q,m,k),j)
    ⟨[.split ⟨k,.top,some t.value.1,t.value.2⟩],
      readNode 1+callWith 4+t.cost+fields 2+formNode 1+formNode 0+formNode 4+formNode 1+push1+produce 1⟩
  | .inner l a =>
    let t := render r M (sideBits w) ((q,m,k),l,a)
    let u := if t.value.1 then ForkKind.stay t.value.2.1 else .mix
    ⟨[.split ⟨k,u,t.value.2.2.1,t.value.2.2.2⟩],
      readNode 2+callWith 5+t.cost+fields 4+test1+formNode 1+formNode 4+formNode 1+push1+produce 1⟩

def strokeWork (ps : Pl) : Cu → MM.Result (List St)
  | .start q m => startMark r M w q m
  | .bottom q m => screenMark r M w m q.face
  | .branch q m k => splitMark r M w q m k q.face
  | .flat _ m a b =>
    let t := render r M (collectFlat w) (m,a,b)
    ⟨[.flat a b t.value],callWith 3+t.cost+formNode 3+push1+produce 1⟩
  | .walk _ m _ e _ x _ =>
    let t := render r M (walkMark w) (m,e,x,ps)
    ⟨[.descend e t.value],callWith 4+t.cost+formNode 2+push1+produce 1⟩
  | _ => ⟨[],formNode 0+produce 1⟩

def markRun : Evt → MM.Result (List St)
  | .receive s z =>
    match s.1.2,z.1 with
    | .idle _ _,.item j fresh =>
      ⟨[.issue j fresh],readNode 2+fields 3+2*test1+fields 2+formNode 2+push1+produce 1⟩
    | _,_ => ⟨[],readNode 2+fields 3+2*test1+formNode 0+produce 1⟩
  | .send s _ =>
    let t := strokeWork r M (w.granted s.1.1) s.2.2 s.1.2
    ⟨t.value,readNode 2+fields 6+readNode 7+callWith 3+t.cost+produce 1⟩

def collectLoop : List Evt → MM.Result (List St)
  | [] => ⟨[],test1+produce 1⟩
  | x::xs =>
    let t := markRun r M w x
    let r := collectLoop xs
    let k := emitMark r.value t.value
    ⟨k.value,test1+fields 2+callWith 2+t.cost+callWith 2+r.cost+callWith 2+k.cost+produce 1⟩


variable {r M w}
theorem strokeWork_eq (fit : Local r w) (ok : Aligned w M) (ps : Pl) (s : Cu) :
    strokeWork r M w ps s = Scalar.strokeWork w ps s := by
  cases s <;> simp only [strokeWork,Scalar.strokeWork,startMark,Scalar.startMark,render_exact fit ok]
  · next q m k => cases q.face <;> simp only [splitMark,Scalar.splitMark,render_exact fit ok]
  · next q m =>
      cases q.face <;> simp only [screenMark,Scalar.screenMark,render_exact fit ok]
      rename_i l a
      cases ((collectScreen w).run (m,l,a)).value <;> rfl

theorem mark_value (fit : Local r w) (m : ∀ i ∈ C, M i = w.matrix i)
    {s : Physical I X K} {e : Pulse I (Mail X I K)} (g : Granted w C C s) :
    markRun r M w (.send s e) = Scalar.markRun w (.send s e) := by
  have v : Aligned (w.granted s.1.1) M := fun i p => m i (g.1 p)
  simp only [markRun,Scalar.markRun,strokeWork_eq (fit.granted _) v]
end ReplayMarks

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
