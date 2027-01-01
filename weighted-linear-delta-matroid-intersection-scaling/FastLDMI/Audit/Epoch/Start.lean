import FastLDMI.Audit.Epoch.Network

/-! No preloaded dynamic columns are assumed at restart. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {link : Memo.Link X I K}

theorem prepared_segment (e : w.size ≤ W) (u : w.stock = ∅)
    {a : Assembly I (Mail X I K)} {d : Script X K D W a.stack}
    {N : Network w.matrix d (received w.matrix X)}
    (p : Prepared C N a.init (blank a.stack))
    (b : Scheme w.T w.H w.plan.base w.matrix) (o : StrictAnti w.plan.ord) :
    Prepared C (networkSegment w e μ a u N) (segment w μ a).init
      (blank (segment w μ a).stack) :=
  ⟨trivial,trivial,(fun _ z => by contradiction),(fun _ z => by contradiction),
    granted_start b o,(fun _ z => by contradiction),(fun _ z => by contradiction),p⟩

theorem prepared_line (h : Cascade w.matrix w.sources w.plan μ w.ports cap L hs link)
    (u : w.stock = ∅) (D : Type) :
    Prepared C (networkLine (D:=D) w u μ L hs) (line w μ L hs).init
      (blank (line w μ L hs).stack) := by
  induction h with
  | bottom => exact ⟨trivial,trivial⟩
  | push s _ _ ih => exact prepared_segment _ _ ih s.scheme s.order

theorem prepared_stack (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (u : w.stock = ∅) (D : Type) :
    Prepared C (wired w u μ hs D) (conveyor w μ hs D).init
      (blank (conveyor w μ hs D).stack) :=
  ⟨trivial,trivial,prepared_line h u D⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
