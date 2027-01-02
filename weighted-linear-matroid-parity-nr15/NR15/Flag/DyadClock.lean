import NR15.Flag.JournalBatch

/-! A dyad is evaluated just after its final stage in the given
direction of travel. There is at most one possible job at each
time and depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h q : ℕ} {P : ℕ → Prop}
    {e : Bool} {ι : Type*} {T : ι → ℝ}

def visit (n : ℕ) (e : Bool) (q : ℕ) := if e then n-1-q else q
def job (n : ℕ) (e : Bool) (w q : ℕ) := visit n e q / w
def bound (e : Bool) (w k : ℕ) := if e then w*k else w*k+w-1
def stamp (n : ℕ) (e : Bool) (w k : ℕ) := visit n e (bound e w k)
def fires (n : ℕ) (e : Bool) (w q : ℕ) :=
  let k := job n e w q
  decide (w*k+w ≤ n) && decide (visit n e q = bound e w k)

theorem visit_lt (u : q < n) : visit n e q < n := by
  unfold visit; split <;> omega
theorem visit_visit (u : q < n) : visit n e (visit n e q) = q := by
  cases e <;> simp [visit]; omega
theorem visit_inj (u : q < n) (v : j < n) (d : visit n e q = visit n e j) : q = j :=
  (visit_visit u).symm.trans ((congrArg (visit n e) d).trans (visit_visit v))
theorem hit (d : 0 < w) : Inside w k (bound e w k) := by
  rw [Inside,bound,Nat.mul_succ]
  split <;> omega
theorem valid (d : 0 < w) (h : w*k+w ≤ n) : bound e w k < n := by
  unfold bound; split <;> omega
theorem stamped (d : 0 < w) (h : w*k+w ≤ n) : stamp n e w k < n :=
  visit_lt (valid d h)
theorem marked (d : 0 < w) (h : w*k+w ≤ n) : job n e w (stamp n e w k) = k := by
  rw [job,stamp,visit_visit (valid d h)]
  exact (inside_iff d).mp (hit d)
theorem due (d : 0 < w) (h : w*k+w ≤ n) : fires n e w (stamp n e w k) := by
  apply Bool.and_eq_true_iff.mpr
  rw [marked d h,stamp]
  exact ⟨decide_eq_true h,decide_eq_true (visit_visit (valid d h))⟩
theorem complete (p : fires n e w q) : w*job n e w q+w ≤ n :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
theorem end_time (u : q < n) (p : fires n e w q) : stamp n e w (job n e w q) = q := by
  have a : visit n e q = bound e w (job n e w q) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp p).2
  rw [stamp,← a,visit_visit u]

end NR15.Flag.Dyad
