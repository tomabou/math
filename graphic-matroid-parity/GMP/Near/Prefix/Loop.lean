import GMP.Near.Prefix.Step

/-!
# Cost of inspecting one list

Each nonfinal iteration strictly decreases the remaining credit.
The final step returns the answer of the same program whose bank
inequality is proved here.
-/

namespace GMP.Near.Prefix

open GMP.Cost

variable {E : Type}

def Running (W : World E) (v : Span) (s : State E) :=
  W.valid s.1 ∧ Saved W v s.2.1 ∧ Holding W v s.2.1 s.2.2.1

def left (s : State E) := pending s.2.1 s.2.2.1

def Paid (W : World E) (v : Span) (A : ℕ) (s : State E) (y : Run (Reply E)) :=
  W.valid y.1.1.1 ∧ Progress W v s.2.1 s.2.2.1 (y.1.1.2,y.1.2) ∧
    y.2+3+W.bank y.1.1.1 ≤ A+W.bank s.1

def Complete (W : World E) (v : Span) (A : ℕ) (s : State E) (z : Run (State E)) :=
  W.valid z.1.1 ∧ Saved W v z.1.2.1 ∧ Describes W.color (W.Inside v) z.1.2.2 ∧
    z.2+W.bank z.1.1 + A*credit z.1.2.1 ≤ W.bank s.1 + A*(left s + 1)

variable {b : Backend E} {M N C A : ℕ} {W : World E} {v : Span} {s : State E}
    {y : Run (Reply E)} {z : Run (State E)}

theorem paid (bd : Bound b M N) (laws : Laws b W C) (h : Running W v s) :
    Paid W v (M+N+C+8) s (step b s) := by
  obtain ⟨e,q⟩ := s
  change W.valid e ∧ Saved W v q.1 ∧ Holding W v q.1 q.2.1 at h
  obtain ⟨ok,sv,held⟩ := h
  unfold Paid
  by_cases eq : target q = q.1.2.2
  · obtain ⟨same,cost⟩ := step_last (e := e) bd eq
    rw [same]
    exact ⟨ok,sv.exhausted held eq,by simp only; omega⟩
  have le : target q ≤ q.1.2.2 := by
    have := sv.right
    have := sv.middle
    have := sv.limit
    unfold target
    split <;> omega
  have lt := (lt_of_le_of_ne le eq).trans_le (sv.limit.le.trans sv.bounded)
  obtain ⟨same,cost⟩ := step_get (e := e) bd eq
  obtain ⟨valid,answer,time⟩ := laws.get e ok _ lt
  rw [same]
  exact ⟨valid,choose_ok laws valid q sv held eq answer,by simp only; omega⟩

theorem Paid.stop (h : Paid W v A s y) (flag : y.1.2 = true) :
    Complete W v A s (y.1.1,y.2+2) := by
  obtain ⟨ok,⟨sv,p⟩,cost⟩ := h
  simp only [flag,ite_true] at p
  refine ⟨ok,sv,p.1,?_⟩
  have le : credit y.1.1.2.1 ≤ left s := p.2
  have := Nat.mul_le_mul_left A le
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem Paid.more (h : Paid W v A s y) (flag : y.1.2 ≠ true) :
    Running W v y.1.1 ∧ left y.1.1 < left s := by
  obtain ⟨ok,⟨sv,p⟩,_⟩ := h
  simp only [ite_eq_right flag] at p
  exact ⟨⟨ok,sv,p.1⟩,p.2⟩

theorem Paid.finish (h : Paid W v A s y) (less : left y.1.1 < left s)
    (last : Complete W v A y.1.1 z) :
    Complete W v A s (z.1,y.2+3+z.2) := by
  obtain ⟨ok,sv,desc,cost⟩ := last
  refine ⟨ok,sv,desc,?_⟩
  have := h.2.2
  have pay := Nat.mul_le_mul_left A (show left y.1.1+1 ≤ left s from less)
  rw [Nat.mul_add A (left s),Nat.mul_one]
  simp only
  omega

theorem loop_spec (bd : Bound b M N) (laws : Laws b W C) (h : Running W v s)
    (n ix : ℕ) (enough : left s < n) :
    Complete W v (M+N+C+8) s (untilFrom (fun _ => step b) n ix s) := by
  induction n generalizing s ix with
  | zero => omega
  | succ n ih =>
    have pay := paid bd laws h
    rw [untilFrom]
    split
    next stop => exact pay.stop stop
    next go =>
      obtain ⟨run,less⟩ := pay.more go
      exact pay.finish less (ih run (ix+1) (by omega))

end GMP.Near.Prefix
