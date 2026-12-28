import GMP.Adaptive.Success

/-!
# The continuation and the observed part obey one estimate

Only the branch that passes the volume test uses the linear estimate.
On a failed test we charge the additional scan and invoke the uniform
theorem for the original fixed cutoff. The continuation is fixed before
seeing either the volume or the number of surviving labels.
-/

namespace GMP.Adaptive

open Execution

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def Good (C : ℝ) (z : Log Shortcut.Answer) : Prop :=
  z.1.size = m ∧ G.Maximum (GMP.decode m z.1) ∧
    (z.2.length : ℝ) ≤ C * Simplified.rate G

def Priced (p : GraphicCode) (z : Log Shortcut.Answer) : Prop :=
  z.2.length = Compact.outside G (GMP.decode m z.1).card +
    (Compact.attempted (chosen L G) G + Compact.carried (chosen L G) G p) + overhead L G

theorem direct (p : GraphicCode) (ok : allowed G L = true) :
    let z := (algorithm L p).eval (GMP.encode G)
    Good G (charge L) z ∧ Priced L G p z ∧ z.2.length ≤ factor L*(n+m+1) := by
  dsimp only
  obtain ⟨z,yes⟩ := returns L G ok
  obtain ⟨_,size,best,price,estimate,done⟩ := certificate L G yes
  have small : G.retained.card ≤ chosen L G := by rw [chosen,ite_eq_left ok]
  have no := Compact.no_extra (chosen L G) G p (Compact.ready_small _ _ small)
  have paid := estimate ok
  rw [(Code.executes_iff ..).mp (done p)]
  exact ⟨⟨size,best,(Nat.cast_le.mpr paid).trans (fit L G)⟩,
    by rw [Priced,no,Nat.add_zero]; exact price,paid⟩

theorem combined (p : GraphicCode) {C : ℝ} (pos : 0 ≤ C)
    (base : ∀ w, (Compact.algorithm L p).Executes (GMP.encode G) w →
      Good G C w ∧ w.2.length = Compact.outside G (GMP.decode m w.1).card +
        (Compact.attempted L G + Compact.carried L G p)) :
    let z := (algorithm L p).eval (GMP.encode G)
    Good G (charge L+C) z ∧ Priced L G p z ∧
      (allowed G L = true → z.2.length ≤ factor L*(n+m+1)) := by
  dsimp only
  by_cases ok : allowed G L = true
  · obtain ⟨⟨size,best,cost⟩,paid,lin⟩ := direct L G p ok
    refine ⟨⟨size,best,?_⟩,paid,fun _ => lin⟩
    exact cost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos)
      (zero_le_one.trans (Simplified.one_le G)))
  obtain ⟨⟨size,best,cost⟩,paid⟩ := base _ ((Code.executes_iff ..).mpr rfl)
  have more := compare_run L G p
  have eq : chosen L G = L := ite_eq_right ok
  rw [eq] at more
  refine ⟨⟨(congrArg Array.size more.same).trans size,?_,?_⟩,?_,fun h => (ok h).elim⟩
  · rw [more.same]
    exact best
  · rw [more.count,Nat.cast_add,add_mul,add_comm]
    exact add_le_add ((Nat.cast_le.mpr (overhead_le L G)).trans (fit L G)) cost
  rw [Priced,more.count,more.same,eq,paid]

end GMP.Adaptive
