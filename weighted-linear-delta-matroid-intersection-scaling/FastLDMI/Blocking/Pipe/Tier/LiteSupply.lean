import FastLDMI.Blocking.Pipe.Tier.LitePort

/-! Wire the physical CPU to the actual numeric service. Each callback obtains its packed rows from the associated response table. -/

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


open Numeric
variable {X₀ V Y : Type} [LinearOrder X₀] [Fintype X₀] {d : Arms.Dag.Order X₀} {q : Room d}
    {N t₀ : ℕ} {a₀ : Lite.Layout (Fin N) q} {o : Arms.Dag.Order (Fin N)}
    {s₀ : Service N V Y K}

namespace Port

def numeric (a : Lite.Layout (Fin N) q) (o : Arms.Dag.Order (Fin N)) (D : Type)
    (s : Service N V Y K) : Port (Fin N) K D where
  Table := Numeric.Table N K
  serve r y m :=
    let u := s.supply r y
    (u,Station.file a o u.value r.columns m)

theorem numeric_valid (b : s₀.Valid t₀) (a : Lite.Layout (Fin N) q)
    (o : Arms.Dag.Order (Fin N)) (D : Type) :
    (numeric a o D s₀).Supplies a.area s₀.value := by
  intro r y m C h
  have j := Station.file_holds a o r.columns m (show Station.holds a s₀.value m C from h)
  have e : Station.file a o (s₀.supply r y).value r.columns m =
      Station.file a o s₀.value r.columns m := by
    apply Station.file_only
    intro i l
    rw [b.ready,Numeric.install_value,if_pos l]
  simp only [numeric,e]
  exact j

theorem actual (l : Ledger (Fin N) D) (y : Numeric.Table N K) (m : Station.Inbox (Fin N) K) :
    (numeric a₀ o D s₀).feed l y m = Station.interleave a₀ o s₀ l y m := by
  induction l generalizing y m with
  | done => rfl
  | send a b c ih jh =>
    simp only [feed,Station.interleave,ih,jh]
    rfl

theorem charges (b : s₀.Valid t₀) (l : Ledger (Fin N) D)
    (y : Numeric.Table N K) (m : Station.Inbox (Fin N) K) :
    (numeric a₀ o D s₀).feed l y m =
      (s₀.run l y,Station.receiveLedger a₀ o s₀.value l m) :=
  (actual l y m).trans (Station.interleave_exact b a₀ o l y m)

end Port

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

