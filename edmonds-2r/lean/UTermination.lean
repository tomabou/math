import UCore

/-!
# Termination and exact accounting without height annotations

The finite execution relation has no constructor for an invalid read
or a division by zero. There is no rule for assigning time to an
arbitrary result. Only the chosen path is traversed. The three counts
record arithmetic gates, single-scalar tests and control transitions.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform

structure Events where
  gates : ℕ
  tests : ℕ
  visits : ℕ
  deriving Repr

namespace Events
def start : Events := ⟨0,0,0⟩
def gate (e : Events) := { e with gates := e.gates+1 }
def test (e : Events) := { e with tests := e.tests+1 }
def visit (e : Events) := { e with visits := e.visits+1 }
def weight (e : Events) := 6*e.gates + 4*e.tests + 4*e.visits
end Events

variable {F α : Type} [Field F] [DecidableEq F]

/-- Big-step semantics. The height instrument is absent from this relation. -/
inductive Stops : Job α → Tape F → Tape F → α → Events → Prop
  | done (s : Tape F) (x : α) : Stops (.ret x) s s x .start
  | gate {s t : Tape F} {a b : Slot} {op : Gate} {k : Slot → Job α} {v : α} {e : Events}
      (ha : s.valid a) (hb : s.valid b) (nz : op = .div → s.read b ≠ 0)
      (tail : Stops (k s.next) (s.push (op.eval (s.read a) (s.read b))) t v e) :
      Stops (.gate op a b k) s t v e.gate
  | test {s t : Tape F} {a : Slot} {k : Bool → Job α} {v : α} {e : Events}
      (ha : s.valid a)
      (tail : Stops (k (decide (s.read a = 0))) s t v e) :
      Stops (.test a k) s t v e.test
  | advance {s t : Tape F} {k : Unit → Job α} {v : α} {e : Events}
      (tail : Stops (k ()) s t v e) : Stops (.advance k) s t v e.visit

variable [Height F] {p : Job α} {s t : Tape F} {e : Events} {v : α}

theorem Stops.agrees (h : Stops p s t v e) :
    (p.run s).val = v ∧ (p.run s).tape = t ∧ (p.run s).cost = e.weight ∧
      (p.run s).safe ∧ t.data.size = s.data.size + e.gates := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,trivial,rfl⟩
  | gate hx hy nz _ ih =>
    obtain ⟨a,b,c,d,g⟩ := ih
    simp only [Job.run,Outcome.before,Events.gate,Events.weight,Tape.push,Array.size_push] at *
    exact ⟨a,b,by omega,⟨⟨hx,hy,nz⟩,d⟩,by omega⟩
  | test hx _ ih =>
    obtain ⟨a,b,c,d,g⟩ := ih
    simp only [Job.run,Outcome.before,Events.test,Events.weight] at *
    exact ⟨a,b,by omega,⟨hx,d⟩,g⟩
  | advance _ ih =>
    obtain ⟨a,b,c,d,g⟩ := ih
    simp only [Job.run,Outcome.before,Events.visit,Events.weight] at *
    exact ⟨a,b,by omega,⟨trivial,d⟩,g⟩

theorem Job.stops (p : Job α) (s : Tape F) (ok : (p.run s).safe) :
    ∃ e, Stops p s (p.run s).tape (p.run s).val e := by
  induction p generalizing s with
  | ret v => exact ⟨_,.done ..⟩
  | gate _ _ _ _ ih =>
    rw [run] at ok ⊢
    obtain ⟨⟨a,b,nz⟩,h⟩ := ok
    obtain ⟨_,tail⟩ := ih _ _ h
    exact ⟨_,.gate a b nz tail⟩
  | test _ _ ih =>
    rw [run] at ok ⊢
    obtain ⟨_,tail⟩ := ih _ _ ok.2
    exact ⟨_,.test ok.1 tail⟩
  | advance _ ih =>
    rw [run] at ok ⊢
    obtain ⟨_,tail⟩ := ih () s ok.2
    exact ⟨_,.advance tail⟩
end SymbolicRank.Uniform
