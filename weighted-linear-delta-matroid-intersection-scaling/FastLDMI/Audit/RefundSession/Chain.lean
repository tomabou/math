import FastLDMI.Audit.RefundSession.Stage

/-! # Concatenation and resumption keep the intermediate handle -/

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

variable {w : Watch q r} {f g : Tapes X r} {x y z : r.State} {n m : ℕ}

theorem Paid.stop (r : Rig I K D α) (w : Watch q r) (x : r.State) (n : ℕ) :
    Paid r w (idle X r n) x x n := by
  induction r generalizing n with
  | finish => rfl
  | layer dev tag b ih =>
    rw [Paid,idle]
    exact ⟨n,0,Monitor.paid.idle ..,ih w.2 x.2 0,rfl⟩

theorem Paid.compose (a : Paid r w f x y n) (b : Paid r w g y z m) :
    Paid r w (append r f g) x z (n+m) := by
  induction r generalizing n m with
  | finish => exact congrArg₂ Nat.add a b
  | layer dev tag t ih =>
    rw [Paid] at a b
    obtain ⟨i,j,r₀,r₁,h⟩ := a
    obtain ⟨k,l,s₀,s₁,e⟩ := b
    rw [Paid,append]
    exact ⟨i+k,j+l,r₀.join s₀,ih r₁ s₁,by omega⟩

theorem Paid.move (a : Paid r w f x y n) (e : n = m) : Paid r w f x y m := e ▸ a

theorem size (r : Rig I K D α) (w : Watch q r) (f : Tapes X r) :
    (collect r w f).tables.length = count r w := by
  induction r with
  | finish => rfl
  | layer dev tag t ih =>
    rw [collect,count,Account.add_count,Monitor.collect_count,ih]

theorem Paid.exact_clock (a : Paid r w f x y n) (h : ready r w x) (s : Scratch X) :
    (collect r w f).clock q s = startup r w + n := by
  induction r generalizing n with
  | finish =>
    rw [Paid] at a
    rw [collect,startup,Account.empty_clock,Nat.zero_add]
    exact a
  | layer dev tag t ih =>
    rw [Paid] at a
    rw [ready] at h
    obtain ⟨i,j,r₀,r₁,g⟩ := a
    rw [collect,startup,Account.add_clock,Monitor.tally r₀ h.1 s,ih r₁ h.2]
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
