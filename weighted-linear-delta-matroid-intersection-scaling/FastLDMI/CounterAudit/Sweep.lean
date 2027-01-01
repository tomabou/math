import FastLDMI.Pulse.Steps
import FastLDMI.Execution.Steps.Events
import FastLDMI.MM.Core

/-! One scalar program counter suffices to run Pulse.steps forwards. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

variable {k : ℕ}

/-- Compare the cursor against a fixed limit, issue the instruction
and advance via one addition. The subtraction in the termination proof
does not occur in any transition. -/
def sweep (p : Fin k → A → Pulse A) (n : ℕ) (h : n ≤ k) (u : ℕ) (x : A) : Result A :=
  let b : Evaluation Bool := ⟨decide (u < n),[.load,.compare,.branch]⟩
  if h' : b.value then
    let i : Fin k := ⟨u,lt_of_lt_of_le (of_decide_eq_true h') h⟩
    let q := p i x
    let j : Evaluation ℕ := ⟨u+1,[.jump,.literal,.arithmetic,.store,.load,.jump]⟩
    let y := sweep p n h j.value q.val
    ⟨y.value,b.events.length+q.time+j.events.length+y.cost⟩
  else ⟨x,b.events.length⟩
termination_by n-u
decreasing_by
  have : u < n := of_decide_eq_true h'
  omega

theorem sweep_prefix (x : A) (p : Fin k → A → Pulse A) (n : ℕ) (h : n ≤ k)
    (u : ℕ) (a : u ≤ n) :
    let z := Pulse.steps x p u (a.trans h)
    let y := Pulse.steps x p n h
    let b := sweep p n h u z.val
    b.value = y.val ∧ z.time + b.cost = y.time + 3 := by
  dsimp only
  rw [sweep]
  by_cases l : u < n
  · have b : u+1 ≤ n := l
    have c := sweep_prefix x p n h (u+1) b
    rw [Pulse.steps] at c
    simp only [Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,Pulse.plus] at c
    simp only [decide_eq_true_eq, l, dite_true, List.length_cons,List.length_nil]
    refine ⟨c.1,?_⟩
    have := c.2
    omega
  · have e : u = n := by omega
    subst u
    simp
termination_by n-u

theorem sweep_ok (x : A) (p : Fin k → A → Pulse A) (n : ℕ) (h : n ≤ k) :
    sweep p n h 0 x = ⟨(Pulse.steps x p n h).val,(Pulse.steps x p n h).time⟩ := by
  obtain ⟨a,b⟩ := sweep_prefix x p n h 0 (Nat.zero_le _)
  change 3+(sweep p n h 0 x).cost = _ at b
  exact congrArg₂ MM.Result.mk a (by omega)

end
end FastLDMI.CounterAudit
