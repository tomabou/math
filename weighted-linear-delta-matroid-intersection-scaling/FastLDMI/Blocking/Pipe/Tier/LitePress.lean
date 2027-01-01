import FastLDMI.Blocking.Pipe.Tier.LiteCheckpoints

/-! A causal pull uses the settled cache from the successful trial. Each call returns its note together with its state update, so an old mutable table need not be retained. -/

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

namespace Chip

def driver (u : Chip I K α β) (m : Station.Inbox I K) :
    Driver I α.Wire β.Wire u.State :=
  materialize (fun x => (u.take m x.1 x.2).value.1) (fun s => (u.poll m s).value.1)

def note (u : Chip I K α β) (m : Station.Inbox I K) :
    StageEvent I α.Wire β.Wire u.State → List u.Note
  | .receive s x => (u.take m s x).value.2
  | .send s _ => (u.poll m s).value.2

def pollFee (u : Chip I K α β) (m : Station.Inbox I K) (s : u.State) :=
  let v := u.poll m s
  match v.value.1 with
  | none => v.cost + dispatchTime
  | some (_,t) => Credit.settled (u.bank s) (u.bank t) v.cost + dispatchTime

def eventFee (u : Chip I K α β) (m : Station.Inbox I K) :
    StageEvent I α.Wire β.Wire u.State → ℕ
  | .receive s x =>
    let v := u.take m s x
    u.pollFee m s + Credit.settled (u.bank s) (u.bank v.value.1) v.cost +
      dispatchTime + inputThen + Flow.watchPrice
  | .send s e => u.pollFee m s + outputThen +
      (if e.message.isSome then returnArgs 1 else pass1) + Flow.watchPrice

def lastFee (u : Chip I K α β) (m : Station.Inbox I K) : Option u.State → ℕ
  | none => 0
  | some s => u.pollFee m s + finalWait

def lineFee (u : Chip I K α β) (m : Station.Inbox I K)
    (l : List (StageEvent I α.Wire β.Wire u.State) × Option u.State) :=
  (l.1.map (u.eventFee m)).sum + u.lastFee m l.2

end Chip

structure ReplayRow (hw : Realizes area mat code dev) (M : Station.Inbox I K)
    (C : Finset I) (x : dev.State) (ds : List α.Wire) (ys : List Q) (win : Bool)
    (bill : Spool.Bill I) (evs : List (StageEvent I P Q R)) (last : Option R) : Prop where
  recorded : ∃ zs es t, β.bundle C ys zs ∧ Log (dev.driver M) x ds zs win bill es t ∧
    es.flatMap (dev.note M) = evs.flatMap hw.mark ∧
    dev.lineFee M (es,t) ≤ 128*Flow.linePrice code (evs,last) + dev.bank x

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

