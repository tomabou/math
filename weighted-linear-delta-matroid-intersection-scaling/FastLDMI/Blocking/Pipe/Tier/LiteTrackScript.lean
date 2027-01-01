import FastLDMI.Blocking.Pipe.Tier.LitePackedBid

/-! Compilation to the weighted checkpoint scheduler. The unique pair port is the outermost driver. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

def launchCode (b : Stage w rq) (μ : List X) (lower : Assembly I (Mail X I K))
    (u : Flow.Script I K D rq.interval rq.term lower.stack) :
    Flow.Script I K D rq.interval rq.term (launch b μ lower).stack :=
  let a := Flow.Script.layer le_rfl .ordinary (release b) u
  let l := Flow.Script.layer le_rfl .ordinary (postLeft w rq) a
  let r := Flow.Script.layer le_rfl .ordinary ((device b).controller (rated b)) l
  let j := Flow.Script.layer le_rfl .ordinary (preRight w rq) r
  let i := Flow.Script.layer le_rfl .ordinary (preLeft w rq) j
  let t := Flow.Script.layer le_rfl .ordinary ((Sensor.device w rq).controller (Sensor.rated b)) i
  .layer le_rfl .ordinary (reader b) t

def trainCode (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (u : TrackList w q L hs) →
      Flow.Script I K D q.interval q.term (train w μ u).stack
  | _,_,.last _ a => .layer le_rfl .ordinary (sourceMeter a w.plan.row w.sources) .finish
  | _,_,.next b u => launchCode b μ (train w μ u) (trainCode w μ D u)

def compiled (μ : List X) (g : Pilot w rq hs) (D : Type) :
    Flow.Script I K D rq.interval rq.term (engine μ g D).stack :=
  .layer le_rfl .pair (bidsMeter D g.base w.plan.row)
    (.layer le_rfl .ordinary (startBids g.base w g.live D) (trainCode w μ D g.body))

/-- Rebuild the mutable slot cells and directory heads before each
trial. Immutable page references and address lists are shared. -/
def installCost (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :=
  let clear := w.dex.len*(readNode 2+test1+8*fetch1+8*store1+pass1)
  let stock := w.dia.len*(test1+store1+arith1+pass1)
  let states := (Sensor.start q w.H w.plan.base K).cost + (start w q μ).cost
  localOps 24 4 48+5*callWith 4+clear+stock+states

theorem install_cost (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    installCost w q μ ≤ 1300*(w.dex.len+w.dia.len+1) := by
  have v := Sensor.start_cost q w.H w.plan.base K
  have t := start_cost w q μ
  have y : w.H.card ≤ w.dia.len := by
    rw [Axis.length_eq];exact card_le_univ _
  simp only [installCost,localOps,Zone.dex,Zone.dia] at *
  scalar_charges


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

