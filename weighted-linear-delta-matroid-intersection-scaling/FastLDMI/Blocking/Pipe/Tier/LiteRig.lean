import FastLDMI.Blocking.Pipe.Tier.LiteBurstFit

/-! A concrete heterogeneous chain. Each wire type can be chosen independently, including tagged cold handles between the desk and the release pair. -/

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

inductive Rig (I K D : Type) [LinearOrder I] [Field K] :
    {P : Type} → Cable I P → Type 1 where
  | finish : Rig I K D (Cable.bare I Unit)
  | layer {P Q} {α : Cable I P} {β : Cable I Q} :
      Chip I K α β → Receipt I K D β.Wire → Rig I K D β → Rig I K D α

namespace Rig

def State : {P : Type} → {α : Cable I P} → Rig I K D α → Type
  | _,_,.finish => Unit
  | _,_,.layer u _ v => u.State × State v

def Reports : {P : Type} → {α : Cable I P} → Rig I K D α → Type
  | _,_,.finish => Unit
  | _,_,.layer u _ v => List u.Note × Reports v

def balance : {P : Type} → {α : Cable I P} → (u : Rig I K D α) → u.State → ℕ
  | _,_,.finish,_ => 0
  | _,_,.layer u _ v,s => u.bank s.1 + balance v s.2

end Rig

inductive WiringPlan (area : Domain I) (A : I → I → K) (l w : ℕ) :
    {P R : Type} → {τ : Tower I P R} → {α : Cable I P} →
    Flow.Script I K D l w τ → Rig I K D α → Type 1 where
  | finish : WiringPlan area A l w .finish .finish
  | layer {P Q R J} {α : Cable I P} {β : Cable I Q} {p : Driver I P Q R}
      {v : Tower I Q J} {s : ℕ} {budget : s ≤ w}
      {rc : Receipt I K D Q} {token : Receipt I K D β.Wire}
      {c : Flow.Controller l s p} {u : Chip I K α β}
      {k : Flow.Script I K D l w v} {z : Rig I K D β} :
      Realizes area A c u → Ticketing β rc token → WiringPlan area A l w k z →
      WiringPlan area A l w (Flow.Script.layer budget rc c k) (.layer u token z)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

