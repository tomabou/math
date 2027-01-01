import FastLDMI.Execution.Control.Coarse

/-! Each candidate and comparison in the scan stays below the fixed-degree rounding slack times the target. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

theorem coarse_within (q : 0 < d) (h : 0 < n) (s : t ≤ n)
    (u : d ≤ b) (v : 2^d*n ≤ b) : Within b (coarseRun d n t).record := by
  have m : n ≤ b := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^d)).trans v
  induction t with
  | zero => simp [coarseRun,Within];omega
  | succ t ih =>
    let c := (coarseRun d n t).value
    have p : 0 < c := by
      unfold c
      rw [(coarse_agrees d n t).1]
      exact (Curve.coarse_spec ..).1
    have a : c^d ≤ b := (coarse_limit h d t).trans v
    have z : c ≤ b := (Nat.le_self_pow q.ne' _).trans a
    have y : (powerRun c d).value ≤ b := by rw [power_value];exact a
    have l : c ≤ (powerRun c d).value := by rw [power_value];exact Nat.le_self_pow q.ne' _
    simp only [coarseRun,within_join]
    refine ⟨⟨⟨⟨?_,ih (by omega)⟩,?_⟩,power_within p le_rfl le_rfl u a⟩,?_⟩
    · simp [Within];omega
    · simpa [Within] using z
    · unfold c at y l z
      split <;> simp [Within] <;> omega

end FastLDMI.Steps.Arithmetic
