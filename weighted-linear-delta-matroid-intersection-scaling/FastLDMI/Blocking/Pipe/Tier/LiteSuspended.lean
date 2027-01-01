import FastLDMI.Blocking.Pipe.Tier.LiteRun

/-! At the join the suspended state keeps its own balance. The next request can consume the expanded inbox and the untouched suffix. -/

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

variable {h₀ : W₀ ≤ W} {ticket : Ticketing β recpt label}
    {first : Result (Delivery I D P Q R)}
    {act : Result (Delivery I D α.Wire β.Wire dev.State)}
    {next₀ : Result (ArrivalLog I D J)} {mid : OutputLog port under}
    {final : Result (ArrivalLog I D (R × J))}
    {end₀ : OutputLog port (.layer dev label under)}
    {i₀ : rig.State} {q₀ : Station.Inbox I K}

theorem joined (f : BurstFit hw C C x first act)
    (a : Simulated evidence port Y₀ first.value.cache
      (port.serve act.value.request T₀ inbox).1.value
      (port.serve act.value.request T₀ inbox).2.value next₀ mid) :
    (WiringPlan.layer (budget:=h₀) hw ticket evidence).Ready next₀.value.cache
      (first.value.state,next₀.value.state) (act.value.state,mid.1.value.state) ∧
      α.bundle next₀.value.cache first.value.rest act.value.rest :=
  ⟨⟨hw.grow (f.grows.trans a.grows) a.grows f.state,a.state⟩,
    Cable.more f.rest (f.grows.trans a.grows)⟩

theorem done (f : BurstFit hw C C x first act)
    (a : Simulated evidence port Y₀ first.value.cache
      (port.serve act.value.request T₀ inbox).1.value
      (port.serve act.value.request T₀ inbox).2.value next₀ mid) :
    Simulated (.layer (budget:=h₀) hw ticket evidence) port (x,Y₀) C T₀ inbox
      (absorb first next₀) (absorb act mid.1,port.thread (port.serve act.value.request T₀ inbox)
        mid.2 (port.wind mid.2.1.value mid.2.2.value)) := by
  refine ⟨f.grows.trans a.grows,(joined (h₀:=h₀) (ticket:=ticket) f a).1,
    a.cache,a.answer,?_,a.packed,?_,?_⟩
  · simp only [absorb,f.request,a.ledger]
  · simp only [absorb,Port.feed,f.request,←a.supply]
  have y := f.price
  have z := a.time
  simp only [absorb,Rig.balance]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

