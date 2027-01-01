import FastLDMI.Audit.RefundSession.Totals

/-! # Exact clock and cardinality for an independently started group -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

structure Tallies (q : Room d) (t : Account X) (n k : ℕ) : Prop where
  time : ∀ s, t.clock q s = n
  count : t.tables.length = k

namespace Tallies

variable {t u : Account X} {n m k l : ℕ}

theorem empty (q : Room d) (n : ℕ) : Tallies q (.empty X n) n 0 :=
  ⟨fun _ => rfl,rfl⟩

theorem offset (a : Tallies q t n k) (m : ℕ) : Tallies q (t.offset m) (n+m) k :=
  ⟨fun s => by rw [Account.offset_clock,a.time],a.count⟩

theorem add (a : Tallies q t n k) (b : Tallies q u m l) :
    Tallies q (t.add u) (n+m) (k+l) :=
  ⟨fun s => by rw [Account.add_clock,a.time,b.time],
   by rw [Account.add_count,a.count,b.count]⟩

theorem move (a : Tallies q t n k) (e : n = m) (v : k = l) :
    Tallies q t m l := by rw [← e,← v];exact a

theorem compute (a : Tallies q t n k) (s : Scratch X) :
    t.other + (t.tables.flatMap fun f => f.events q s).length + t.expired q = n ∧
    t.work q s ≤ n ∧
    (t.work q s < n ↔ 1 < q.interval ∧ ∃ p ∈ t.tables, q.interval ≤ writes p.calls) := by
  rw [← a.time s,← Account.actual]
  exact ⟨rfl,t.charged q s⟩

end Tallies

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
