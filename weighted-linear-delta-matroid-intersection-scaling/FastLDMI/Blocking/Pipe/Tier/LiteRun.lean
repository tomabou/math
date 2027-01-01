import FastLDMI.Blocking.Pipe.Tier.LiteSupply

/-! The physical interpreter invokes the backend and packs its fresh rows before running any consumer of the queued messages. The parent state remains suspended while the child runs. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {hw : Realizes area mat code dev} {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

variable {script : Flow.Script I K D L₀ W τ} {rig : Rig I K D α}
    {line : WiringPlan area mat L₀ W script rig}
    {child : Flow.Script I K D L₀ W v} {under : Rig I K D β}
    {evidence : WiringPlan area mat L₀ W child under}


variable {port : Port I K D} {T₀ : port.Table} {X₀ : rig.State} {Y₀ : under.State}

abbrev OutputLog (port : Port I K D) (r : Rig I K D α) :=
  Result (ArrivalLog I D r.State) × port.Reply

def run (port : Port I K D) (l cap : ℕ) : ℕ → {P : Type} → {α : Cable I P} →
    (rig : Rig I K D α) → rig.State → List α.Wire → Finset I → port.Table →
    Station.Inbox I K → OutputLog port rig
  | _,_,_,.finish,s,xs,C,y,m => (atEnd s xs C,port.wind y m)
  | 0,_,_,.layer _ _ _,s,_,C,y,m => (atLimit s C,port.wind y m)
  | n+1,_,_,.layer u k r,s,xs,C,y,m =>
    let a := runBurst l u k m cap C s.1 xs
    let t := port.serve a.value.request y m
    let b := run port l cap n r s.2 a.value.sent a.value.cache t.1.value t.2.value
    if b.1.value.answer || !a.value.hard then
      (absorb a b.1,port.thread t b.2 (port.wind b.2.1.value b.2.2.value))
    else
      let c := run port l cap n (.layer u k r)
        (a.value.state,b.1.value.state) a.value.rest b.1.value.cache b.2.1.value b.2.2.value
      (rerun a b.1 c.1,port.thread t b.2 c.2)
termination_by structural fuel _ _ _ _ _ _ _ _ => fuel

structure Simulated (line : WiringPlan area mat L₀ W script rig) (port : Port I K D)
    (x : rig.State) (C : Finset I) (y : port.Table) (m : Station.Inbox I K)
    (d : Result (ArrivalLog I D R)) (t : OutputLog port rig) : Prop where
  grows : C ⊆ d.value.cache
  state : line.Ready d.value.cache d.value.state t.1.value.state
  cache : d.value.cache = t.1.value.cache
  answer : d.value.answer = t.1.value.answer
  ledger : d.value.ledger = t.1.value.ledger
  packed : Loaded area mat t.2.2.value d.value.cache
  supply : t.2 = port.feed d.value.ledger y m
  time : t.1.cost + rig.balance t.1.value.state ≤ 128*d.cost + rig.balance x

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

