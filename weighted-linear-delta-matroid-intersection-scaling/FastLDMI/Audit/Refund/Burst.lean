import FastLDMI.Audit.Refund.Payment

/-! # Exact split on a full burst, including an interrupted one -/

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

variable {I K D P Q : Type} [LinearOrder I] [Field K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}


namespace Observe

theorem record_billed (o : Observe q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : dev.State) (xs : List α.Wire) :
    let t := runBurst L dev rec M n E s xs
    let r := Pairing.rawBurst L dev rec M n E s xs
    let f := o.record L rec M n E s xs
    f.Billed (o.names s) (o.names t.value.state) r.cost ∧
    r.cost + dev.bank s = t.cost + dev.bank t.value.state := by
  induction n using Nat.strong_induction_on generalizing E s xs with
  | h n ih =>
    cases n with
    | zero =>
      simp only [record,runBurst,Pairing.rawBurst,Delivery.stop]
      exact ⟨Batch.billed_idle ..,trivial⟩
    | succ n =>
      dsimp only
      rw [record.eq_def,runBurst.eq_def,Pairing.rawBurst.eq_def]
      dsimp only
      cases got : (dev.poll M s).value.1 with
      | none =>
        have a := o.waiting got
        cases xs with
        | nil =>
          dsimp only
          exact ⟨(a.extend _).move (by omega),rfl⟩
        | cons z zs =>
          obtain ⟨b,h⟩ := ih n (Nat.lt_succ_self n) E (dev.take M s z).value.1 zs
          have k := o.taken M s z
          have t := o.equation k
          dsimp only
          exact ⟨(a.join (k.join (b.extend _))).move (by omega),by omega⟩
      | some pair =>
        obtain ⟨e,y⟩ := pair
        have a := o.sending got
        have t := o.equation a
        have lt : n+1-checkout L E e < n+1 := by
          simp only [checkout];split_ifs <;> omega
        obtain ⟨b,h⟩ := ih _ lt (register E e.column) y xs
        simp only [Delivery.post]
        exact ⟨(a.join (b.extend _)).move (by omega),by omega⟩

/-- The ordinary work consists of the callers' non-directory charges.
All observed directory work is separately executed by Direct.history.
There is no validity or full-run assumption on the fuel or messages. -/
theorem burst (o : Observe q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : dev.State)
    (xs : List α.Wire) (p : Tracks c (o.names s)) :
    let t := runBurst L dev rec M n E s xs
    let f := o.record L rec M n E s xs
    let a := history q c f.calls
    Tracks a.value.1 (o.names t.value.state) ∧
    a.value.2 = (bills (o.names s) f.calls).2.1 ∧
    f.other + a.events.length + f.waste q c = t.cost ∧
    (f.other + a.events.length < t.cost ↔
      1 < q.interval ∧ q.interval ≤ c.edits + writes f.calls) := by
  obtain ⟨a,b⟩ := o.record_billed L rec M n E s xs
  rw [o.cash,o.cash] at b
  exact (Batch.Paid.total (f:=o.record L rec M n E s xs) (v:=o.names (runBurst L dev rec M n E s xs).value.state) ⟨_,a,b⟩ p)

end Observe

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
