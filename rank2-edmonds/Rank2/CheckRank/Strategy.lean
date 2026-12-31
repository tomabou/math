import Rank2.CheckRank.StrategySolve

/-!
# A shape-only synthesizer using independent subtree decisions

At fixed depth `w` and height parameter `b`, this search is equivalent
to exhaustive enumeration of complete trees. Only the number of calls
to `Strategy.judge` is estimated here. It has no effect on the on-line
cost of a returned rank or support algorithm, and in particular is not
a polynomial bound on the cost of generating code.
-/
set_option autoImplicit false
namespace Rank2.Synth
open Strategy

def attempts (n p m : ℕ) (full : Bool) (w b : ℕ) : Trial (Candidate n p m) :=
  solve ⟨n,p,m,full,b⟩ w (size n p m) (initial _)

def strategy (n p m : ℕ) (full : Bool) (w b : ℕ) : Option (Candidate n p m) :=
  (attempts n p m full w b).value

variable {n p m w b : ℕ} {full : Bool} {t : Candidate n p m}

theorem attempts_ok :
    (attempts n p m full w b).Solves
      (fun t => t.depth ≤ w ∧ Approved full t b)
      (budget ⟨n,p,m,full,b⟩ w (size n p m)) := by
  apply (solve_ok ⟨n,p,m,full,b⟩ w (size n p m) (initial _)).change _ le_rfl
  intro t
  exact and_congr_right' (works_initial t)

theorem strategy_iff :
    (strategy n p m full w b).isSome = true ↔ Succeeds n p m full w b := by
  exact attempts_ok.iff_some

theorem strategy_good (h : strategy n p m full w b = some t) :
    t.depth ≤ w ∧ Approved full t b :=
  attempts_ok.yes _ h

/-- At most singly exponentially many calls to the universal decision
procedure. The procedure itself can be expensive. -/
theorem strategy_calls_le (n p m : ℕ) (full : Bool) (w b : ℕ) :
    let D := size n p m + w
    (attempts n p m full w b).calls ≤ (min n p + 1)*2^m*(3 + 2*D + 4*D^2)^w :=
  attempts_ok.budget

end Rank2.Synth
