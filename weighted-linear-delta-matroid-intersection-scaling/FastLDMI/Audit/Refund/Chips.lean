import FastLDMI.Audit.Refund.Meter
import FastLDMI.Audit.Pair.Exact

/-! # Observations on a single chip

The observation of an instruction lists its directory requests and
the charge for the remaining instructions. It is required to use the
same input state, output state, and posted charge as that instruction. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}


def successor (dev : Chip I K α β) (m : Station.Inbox I K) (s : dev.State) :=
  match (dev.poll m s).value.1 with
  | none => s
  | some (_,t) => t

structure Observe (q : Room d) (dev : Chip I K α β) where
  names : dev.State → Registry q
  poll : Station.Inbox I K → dev.State → Batch X
  take : Station.Inbox I K → dev.State → α.Wire → Batch X
  cash : ∀ s, dev.bank s = (names s).credit
  polled : ∀ m s, (poll m s).Billed (names s) (names (successor dev m s))
    (dev.poll m s).cost
  taken : ∀ m s z, (take m s z).Billed (names s) (names (dev.take m s z).value.1)
    (dev.take m s z).cost

theorem Batch.Billed.covers {n : ℕ} {v : Registry q} {f : Batch X}
    (b : f.Billed u v n) : Credit.Covers u.credit v.credit n := by
  have p : Tracks ⟨u.table,u.table.age⟩ u := ⟨rfl,rfl⟩
  have t := (b.receipt p).2.2.1
  exact (Nat.le_add_left ..).trans t.le

theorem Batch.Billed.extend {n : ℕ} {v : Registry q} {f : Batch X}
    (b : f.Billed u v n) (m : ℕ) :
    (f.join (.idle X m)).Billed u v (n+m) :=
  b.join (Batch.billed_idle ..)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
