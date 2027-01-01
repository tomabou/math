import FastLDMI.Blocking.Pipe.Tier.LiteLinkage

/-! Separate the backend and CPU counters at a numerical request. There is no operation here that inspects the continuation before issuing the request. -/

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


structure Port (I K D : Type) where
  Table : Type
  serve : Request I D → Table → Station.Inbox I K →
    Result Table × Result (Station.Inbox I K)

namespace Port
abbrev Reply (u : Port I K D) := Result u.Table × Result (Station.Inbox I K)

def wind (u : Port I K D) (t : u.Table) (m : Station.Inbox I K) : u.Reply :=
  (⟨t,test1+produce 1⟩,⟨m,test1+produce 1⟩)

def thread (u : Port I K D) (a b c : u.Reply) : u.Reply :=
  (⟨c.1.value,readNode 3+fields 5+3*callWith 3+a.1.cost+b.1.cost+c.1.cost+produce 1⟩,
   ⟨c.2.value,readNode 3+fetch1+3*callWith 5+a.2.cost+b.2.cost+c.2.cost+produce 1⟩)

def feed (u : Port I K D) :
    Ledger I D → u.Table → Station.Inbox I K → u.Reply
  | .done,y,m => u.wind y m
  | .send r x z,y,m =>
    let a := u.serve r y m
    let b := u.feed x a.1.value a.2.value
    let c := u.feed z b.1.value b.2.value
    u.thread a b c

def Supplies (u : Port I K D) (s : Domain I) (A : I → I → K) :=
  ∀ r y m C, Loaded s A m C →
    Loaded s A (u.serve r y m).2.value (C ∪ r.columns.toFinset)

def localCache {X : Type} [LinearOrder X] [Fintype X] {d : Arms.Dag.Order X} {q : Room d}
    (a : Lite.Layout I q) (o : Arms.Dag.Order I) (A : I → I → K) (D : Type) :
    Port I K D where
  Table := Unit
  serve r _ m := (⟨(),0⟩,Station.file a o A r.columns m)

theorem cache_valid {X : Type} [LinearOrder X] [Fintype X] {d : Arms.Dag.Order X}
    {q : Room d} (a : Lite.Layout I q) (o : Arms.Dag.Order I)
    (A : I → I → K) (D : Type) : (localCache a o A D).Supplies a.area A :=
  fun r _ m _ h => Station.file_holds a o r.columns m h

end Port

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

