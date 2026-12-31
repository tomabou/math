import Rank2.Dense.Executable
import Rank2.Priority.Witness
import Rank2.Uniform.Strict
import Rank2.Uniform.Verified
import Rank2.Resize.Short
import Rank2.UniformDense.Verified

/-!
# General rank-two Edmonds problem, with solution recovery

The generator receives just the slack index, three natural dimensions,
and one output-mode bit. The selected pseudocode is independent of the
field and input values. The cost is that of executing this code.
-/
set_option autoImplicit false
namespace Rank2
open Synth Pencil Polynomial

theorem program_rate {s : ℕ} {ε : ℝ} (he : slack s ≤ ε) :
    Contract ε (program s) :=
  program_rate_of (covered s) he

/-- One slack index suffices for both input formats and output modes. For rational input,
the same execution additionally has bounded binary lengths at every
visited operation, including the integers before reduction. -/
theorem main {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, Audit.Dense.Guarantee s ε ∧
    UniformDense.Transfer ε (program s) ∧
    Resize.General (Resize.config s) (9/4+ε) (9/4) ε ∧
    (∃ A : ℝ, 0 < A ∧ ∀ full, Resize.Verified (Resize.fast s full) full
      (fun n p m => A * Resize.fastTime ε full n p m)) ∧
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      let q := program s n p m full
      Normal.Simple (2+n+p+m) q ∧
      (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : K → ℕ),
        let R := q.run g a
        R.val.1 = rank a (Support.all m) ∧
        R.work ≤ q.longest ∧ (q.longest:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
          (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) ∧
        (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) ∧
      (∀ a : Data n p m ℚ, Precision.Covers q a (P.eval (Precision.binaryLength a))) := by
  obtain ⟨s,hs⟩ := small_slack hε
  have h := program_rate hs
  exact ⟨s,Audit.Dense.guarantee hε h,UniformDense.transfer hε h,
    Resize.uniform_grid hε hs,Resize.fast_verified hs h,h.execution⟩

/-- The very generator used in Examples.lean, with an explicit strict exponent. -/
theorem concrete {C : ℝ} (hC : 0 < C) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ (2996:ℝ)/1000 < 3 ∧
      ∀ (n p m : ℕ) (full : Bool), (extent n p m : ℝ) ≤ C*width m →
      let q := program 999 n p m full
      Normal.Simple (2+n+p+m) q ∧
      (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : K → ℕ),
        let R := q.run g a
        R.val.1 = rank a (Support.all m) ∧
        R.work ≤ q.longest ∧ (q.longest:ℝ) ≤ D*(width m:ℝ)^(if full then (3501:ℝ)/1000 else (2996:ℝ)/1000) ∧
        (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) ∧
      (∀ a : Data n p m ℚ, Precision.Covers q a (P.eval (Precision.binaryLength a))) :=
  strict_of (covered 999) hC

end Rank2
