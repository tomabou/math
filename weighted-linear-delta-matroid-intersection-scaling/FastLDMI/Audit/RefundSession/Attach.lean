import FastLDMI.Audit.RefundSession.Monitor

/-! # Attach actual recorder calls to the burst and playback clocks -/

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
variable {I K D P Q : Type} [LinearOrder I] [Field K] [Fintype X]
  {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
  {r : Rig I K D α} {child : Rig I K D β} {tag : Receipt I K D β.Wire}

namespace Monitor

def burst (p : Monitor q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : dev.State)
    (xs : List α.Wire) : Batch X :=
  match p with
  | .fixed _ => .idle X (runBurst L dev rec M n E s xs).cost
  | .live o _ => o.record L rec M n E s xs

theorem burst_paid (p : Monitor q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : dev.State)
    (xs : List α.Wire) :
    let t := runBurst L dev rec M n E s xs
    p.paid (p.burst L rec M n E s xs) s t.value.state t.cost := by
  cases p with
  | fixed => rfl
  | live o a => exact o.record_paid ..

def replay (p : Monitor q dev) (M : Station.Inbox I K)
    (row : List (StageEvent I α.Wire β.Wire dev.State) × Option dev.State) : Batch X :=
  match p with
  | .fixed _ => .idle X (dev.lineFee M row)
  | .live o _ => o.line M row.1 row.2

theorem replay_paid (p : Monitor q dev) {M : Station.Inbox I K} {s : dev.State}
    {xs : List α.Wire} {ys : List β.Wire} {win : Bool} {bill : Spool.Bill I}
    {row : List (StageEvent I α.Wire β.Wire dev.State) × Option dev.State}
    (h : Log (dev.driver M) s xs ys win bill row.1 row.2) :
    ∃ t, p.paid (p.replay M row) s t (dev.lineFee M row) := by
  cases p with
  | fixed => exact ⟨s,rfl⟩
  | live o a =>
    obtain ⟨t,_,b⟩ := o.line_paid h
    exact ⟨t,b⟩

end Monitor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
