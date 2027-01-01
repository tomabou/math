import FastLDMI.Blocking.Pipe.Tier.LiteSuspended

/-! The child and restart balances telescope across consecutive suspensions. No bank is paid twice, including when the last burst stops with fuel exhausted. -/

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

theorem resumed (f : BurstFit hw C C x first act)
    (a : Simulated evidence port Y₀ first.value.cache
      (port.serve act.value.request T₀ inbox).1.value
      (port.serve act.value.request T₀ inbox).2.value next₀ mid)
    (r : Simulated (.layer (budget:=h₀) hw ticket evidence) port
      (act.value.state,mid.1.value.state) next₀.value.cache mid.2.1.value mid.2.2.value final end₀) :
    Simulated (.layer (budget:=h₀) hw ticket evidence) port (x,Y₀) C T₀ inbox
      (rerun first next₀ final)
      (rerun act mid.1 end₀.1,port.thread (port.serve act.value.request T₀ inbox) mid.2 end₀.2) := by
  refine ⟨f.grows.trans (a.grows.trans r.grows),r.state,
    r.cache,r.answer,?_,r.packed,?_,?_⟩
  · simp only [rerun,f.request,a.ledger,r.ledger]
  · simp only [rerun,Port.feed,f.request,←a.supply,←r.supply]
  have y := f.price
  have z := a.time
  have k := r.time
  simp only [rerun,Rig.balance] at k ⊢
  omega

theorem loaded_burst (p : port.Supplies area mat) (h : Loaded area mat inbox C)
    (k : BurstFit hw C C x first act)
    (r : ∃ a, Stored C a first.value.request ∧ first.value.cache = a.stock C) :
    Loaded area mat (port.serve act.value.request T₀ inbox).2.value first.value.cache := by
  obtain ⟨a,g,u⟩ := r
  rw [u,←(Numeric.advance g).2,←k.request]
  exact p first.value.request T₀ inbox _ h

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

