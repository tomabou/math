import FastLDMI.Audit.Refund.Cadence

/-! # Interleaving ordinary work with observations of actual directory calls -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

/-- This records a list of commands and the time consumed outside those
commands. Observations are not used to choose the next operation. -/
structure Batch (X : Type) where
  calls : Requests X
  other : ℕ

namespace Batch

def join (f g : Batch X) : Batch X := ⟨f.calls ++ g.calls,f.other + g.other⟩
def idle (X : Type) (n : ℕ) : Batch X := ⟨[],n⟩
def one (k : Command X) (s : Workspace X) : Batch X := ⟨[(k,s)],0⟩
def work (f : Batch X) (q : Room d) (c : Current X) :=
  f.other + (history q c f.calls).events.length
def waste (f : Batch X) (q : Room d) (c : Current X) :=
  (losses q c.edits f.calls).sum

variable [Fintype X] {f g : Batch X} {v w : Registry q} {n m : ℕ}

def Billed (f : Batch X) (u v : Registry q) (n : ℕ) : Prop :=
  (bills u f.calls).1 = v ∧ f.other + (bills u f.calls).2.2.sum = n

theorem append_bills (u : Registry q) (l r : Requests X) :
    (bills u (l ++ r)).1 = (bills (bills u l).1 r).1 ∧
    (bills u (l ++ r)).2.2.sum =
      (bills u l).2.2.sum + (bills (bills u l).1 r).2.2.sum := by
  induction l generalizing u with
  | nil => simp [bills]
  | cons i l ih =>
    obtain ⟨k,s⟩ := i
    simp only [List.cons_append,bills,List.sum_cons]
    obtain ⟨z,t⟩ := ih (account u k).value.1
    exact ⟨z,by omega⟩

theorem Billed.join (a : f.Billed u v n) (b : g.Billed v w m) :
    (f.join g).Billed u w (n+m) := by
  obtain ⟨r,t⟩ := a
  obtain ⟨z,h⟩ := b
  obtain ⟨x,y⟩ := append_bills u f.calls g.calls
  rw [r] at x y
  exact ⟨x.trans z,by simp only [Batch.join];omega⟩

theorem billed_idle (u : Registry q) (n : ℕ) : (idle X n).Billed u u n := ⟨rfl,rfl⟩

theorem billed_one (u : Registry q) (k : Command X) (s : Workspace X) :
    (one k s).Billed u (account u k).value.1 (account u k).cost := by
  exact ⟨rfl,by simp only [one,bills,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]⟩

theorem Billed.receipt (a : f.Billed u v n) (h : Tracks c u) :
    Tracks (history q c f.calls).value.1 v ∧
    (history q c f.calls).value.2 = (bills u f.calls).2.1 ∧
    f.work q c + f.waste q c + v.credit = n + u.credit ∧
    f.work q c + f.waste q c = Credit.settled u.credit v.credit n := by
  obtain ⟨z,t,j,k⟩ := history_eq h f.calls
  obtain ⟨rfl,rfl⟩ := a
  simp only [work,waste,Credit.settled]
  exact ⟨z,t,by omega,by omega⟩
end Batch

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
