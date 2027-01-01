import FastLDMI.Audit.RefundSession.Totals

/-! # Distinguishing the chips with a mutable directory

Monitor.live requires the actual Observe and Startup implementations.
The other chips in the installed rig have identically zero credit. -/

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

inductive Monitor (q : Room d) (dev : Chip I K α β) where
  | fixed : (∀ s, dev.bank s = 0) → Monitor q dev
  | live : (o : Observe q dev) → Startup o → Monitor q dev

namespace Monitor

def ready : Monitor q dev → dev.State → Prop
  | .fixed _, _ => True
  | .live _ a, x => x = a.first.value

def fee : Monitor q dev → ℕ
  | .fixed _ => 0
  | .live _ a => a.first.cost

def count : Monitor q dev → ℕ
  | .fixed _ => 0
  | .live _ _ => 1

def collect : Monitor q dev → Batch X → Account X
  | .fixed _, f => .empty X f.other
  | .live _ a, f => ⟨[⟨a.keys,a.marks,f.calls⟩],a.other+f.other⟩

def paid : Monitor q dev → Batch X → dev.State → dev.State → ℕ → Prop
  | .fixed _, f, _, _, n => f = .idle X n
  | .live o _, f, x, y, n => f.Paid (o.names x) (o.names y) n

variable {p : Monitor q dev} {x y z : dev.State} {f g : Batch X} {n m : ℕ}

theorem paid.idle (p : Monitor q dev) (x : dev.State) (n : ℕ) :
    p.paid (.idle X n) x x n := by
  cases p with
  | fixed => rfl
  | live => exact (Batch.billed_idle ..).neutral

theorem paid.join (a : p.paid f x y n) (b : p.paid g y z m) :
    p.paid (f.join g) x z (n+m) := by
  cases p with
  | fixed =>
    simp only [paid] at a b ⊢
    rw [a,b]
    rfl
  | live o t => exact Batch.Paid.join a b

theorem paid.move (a : p.paid f x y n) (e : n = m) : p.paid f x y m := e ▸ a

theorem tally (b : p.paid f x y n) (h : p.ready x) (s : Scratch X) :
    (p.collect f).clock q s = p.fee + n := by
  cases p with
  | fixed =>
    simp only [paid] at b
    rw [b]
    exact (Nat.zero_add n).symm
  | live o a =>
    simp only [ready] at h
    subst x
    have t := (a.total s (f:=f) (t:=y) (n:=n) b).2.2.1
    simpa only [collect,Account.clock,Account.work,Account.expired,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Lifetime.events,Lifetime.expired,
      fee] using t

theorem collect_count (p : Monitor q dev) (f : Batch X) :
    (p.collect f).tables.length = p.count := by
  cases p <;> rfl

end Monitor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
