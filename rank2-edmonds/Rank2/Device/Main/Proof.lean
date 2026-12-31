import Rank2.Device.File.Load

/-! The same compiled evaluator computes the answer, charges its work
and monitors the rational intermediates. This result is quantified over
every admissible parameter file and every positive relaxation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace Rank2.Device.Image
open Complete UniformResult
open Synth (slack slack_pos)
variable {δ ε : ℝ}

theorem loosen (h : δ ≤ ε) (full : Bool) (n p m : ℕ) :
    Resize.fastTime δ full n p m ≤ Resize.fastTime ε full n p m := by
  refine add_le_add (Resize.front_mono (by linarith) _ _ _) ?_
  unfold Resize.power
  exact Real.rpow_le_rpow_of_exponent_le (Assembly.width_one _) (by linarith)

theorem complete (r : Device.Image) (he : slack r.precision ≤ ε) :
    ∃ A : ℝ, 0 < A ∧ r.program.Checked (slack r.precision) ∧
      ∀ full, Stable (r.program.run full) ∧ Binary (r.program.run full) ∧
        Statement (r.program.run full) full
          (fun n p m => A * Resize.fastTime ε full n p m) ∧
        Statement (r.program.run full) full (fun n p m =>
          (2*A) * ((extent n p m:ℝ)^(9/4+ε) +
            (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε))) := by
  have hε := (slack_pos _).trans_le he
  obtain ⟨A,hA,hc,hf⟩ := r.sound
  refine ⟨A,hA,hc,fun full => ?_⟩
  obtain ⟨hs,hw⟩ := hf full
  have ht : Statement (r.program.run full) full
      (fun n p m => A * Resize.fastTime ε full n p m) :=
    hw.mono fun n p m => mul_le_mul_of_nonneg_left (loosen he full n p m) hA.le
  have hu : Statement (r.program.run full) full (fun n p m =>
      (2*A) * cost ε full n p m) := by
    refine ht.mono fun n p m => ?_
    rw [mul_comm 2 A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (times hε full n p m) hA.le
  exact ⟨hs,binary (full:=full) hε (by positivity) hu,ht,hu⟩

end Rank2.Device.Image
