import FastLDMI.Audit.MarkedTrace.Receipts

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

/-- Number of scalar operations performed outside the six routines. -/
def count (p : Path T I K) := (scalar p).length

theorem count_append (p q : Path T I K) : count (p ++ q) = count p + count q := by
  simp [count,scalar]

theorem count_basic (l : List Steps.Event) : count (basic l : Path T I K) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

variable {c : Marked.Controller T I K} {p : Pulse A} {f : A → Pulse B}

theorem count_local (a : Replay p) :
    count (localStep c a).run.path = p.time := (count_basic _).trans a.ok.2

theorem count_call (r : Routine T I K A) :
    count (invoke c r).run.path = 0 := rfl

theorem count_chain (a : Report c p) (b : ∀ x, Report c (f x)) :
    count (chain a b).run.path = count a.run.path + 1 + count (b p.val).run.path := by
  dsimp only [chain]
  rw [count_append,count_append,count_basic,a.ok.1]
  rfl

theorem count_after (a : Replay p) (b : ∀ x, Report c (f x)) :
    count (after a b).run.path = p.time + 1 + count (b p.val).run.path := by
  rw [after,count_chain,count_local]

end
end FastLDMI.Audit.MarkedTrace
