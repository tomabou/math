import FastLDMI.Blocking.Pipe.Tier.LiteRig

/-! The state invariant for the entire chain at a checkpoint. Every pending request has then become available, including all addresses named in the suspended states. -/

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


namespace WiringPlan

def Ready : {P R : Type} → {τ : Tower I P R} → {α : Cable I P} →
    {c : Flow.Script I K D L₀ W τ} → {u : Rig I K D α} →
    WiringPlan area mat L₀ W c u → Finset I → R → u.State → Prop
  | _,_,_,_,_,_,.finish,_,_,_ => True
  | _,_,_,_,_,_,.layer h _ p,C,s,x => h.valid C C s.1 x.1 ∧ Ready p C s.2 x.2

def notes : {P R : Type} → {τ : Tower I P R} → {α : Cable I P} →
    {c : Flow.Script I K D L₀ W τ} → {u : Rig I K D α} →
    WiringPlan area mat L₀ W c u → Sheet τ → u.Reports
  | _,_,_,_,_,_,.finish,_ => ()
  | _,_,_,_,_,_,.layer h _ p,s => (s.1.1.flatMap h.mark, notes p s.2)

theorem move {x : rig.State}
    (h : line.Ready C s x) (e : C ⊆ E) : line.Ready E s x := by
  induction line with
  | finish => trivial
  | layer a t p ih => exact ⟨a.grow e e h.1,ih h.2⟩

end WiringPlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

