import FastLDMI.Blocking.Pipe.Tier.LitePressRow

/-! The right-to-left pull is the same causal interpreter operating on physical states and queue entries. Record only the notes returned by the issuing instruction. -/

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

variable {evs : List (StageEvent I P Q R)} {last : Option R}
   {z₀ : α.Wire} {sheet : Sheet τ}

namespace Rig

def tower (m : Station.Inbox I K) : {P : Type} → {α : Cable I P} →
    (g : Rig I K D α) → Tower I α.Wire g.State
  | _,_,.finish => .endpt
  | _,_,.layer u _ g => .layer (u.driver m) (tower m g)

def collect (m : Station.Inbox I K) : {P : Type} → {α : Cable I P} →
    (g : Rig I K D α) → Sheet (tower m g) → g.Reports
  | _,_,.finish,_ => ()
  | _,_,.layer u _ g,s => (s.1.1.flatMap (u.note m),collect m g s.2)

def fee (m : Station.Inbox I K) : {P : Type} → {α : Cable I P} →
    (g : Rig I K D α) → Sheet (tower m g) → ℕ
  | _,_,.finish,_ => offload
  | _,_,.layer u _ g,s => prepareStage + u.lineFee m s.1 + fee m g s.2

def Plays (g : Rig I K D α) (m : Station.Inbox I K) (x : g.State) (xs : List α.Wire)
    (win : Bool) (p : Result g.Reports) :=
  ∃ b s, Scalar.Causal (g.tower m) x xs win b s ∧ p = ⟨g.collect m s,g.fee m s⟩

theorem Plays.unique {u v : Result rig.Reports}
    (a : rig.Plays inbox X₀ as' win u) (b : rig.Plays inbox X₀ as' win v) :
    u = v := by
  obtain ⟨_,_,a,rfl⟩ := a
  obtain ⟨_,_,b,rfl⟩ := b
  rw [(a.unique b (.id ..)).2.2]

end Rig

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

