import Rank2.Device.Main.Proof

/-!
# Deterministic rank-two Edmonds algorithm with explicit finite constants

`compiled` is the main theorem. For a given slack, choose a natural
precision index and a fixed finite list of natural numbers. The proof of
admissibility of the list is erased. All numerical tables, controllers
and the two solvers are built by the same closed definitions at every
precision. See `Device.Image` for the format, `Complete.Program.run` for
the evaluated procedure and `UniformResult.Statement` for its contract.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Rank2
open UniformResult Complete

/-- Fix the finite constants once, then handle both output modes,
every shape and every commutative base field. The tighter estimate
retains `min m (n*p)` and the second estimate uses the original variable
count. For dense coefficient arrays both estimates include a separate
scan allowance in `Statement`. The same run supplies all observations. -/
theorem compiled {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : Device.Image) (A : ℝ),
      Synth.slack r.precision ≤ ε ∧ Device.File.put r.load = r.words ∧
      0 < A ∧ r.program.Checked (Synth.slack r.precision) ∧
      ∀ full, Stable (r.program.run full) ∧ Complete.Binary (r.program.run full) ∧
        Statement (r.program.run full) full
          (fun n p m => A * Resize.fastTime ε full n p m) ∧
        Statement (r.program.run full) full (fun n p m =>
          (2*A) * ((extent n p m:ℝ)^(9/4+ε) +
            (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε))) := by
  obtain ⟨i,hi⟩ := Synth.small_slack hε
  obtain ⟨r,hr⟩ := Device.Image.exists_for i
  rw [←hr] at hi
  obtain ⟨A,h⟩ := r.complete hi
  exact ⟨r,A,hi,r.roundtrip,h⟩

/-- An explicit choice of precision. Both statements use total
dimension `1+n+p+m`. On factored inputs there is no dense scan term. -/
theorem compiled_strict :
    ∃ (r : Device.Image) (A : ℝ), r.precision = 999 ∧ 0 < A ∧
      r.program.Checked (1/1000) ∧ (2996:ℝ)/1000 < 3 ∧
      ∀ full, Stable (r.program.run full) ∧ Complete.Binary (r.program.run full) ∧
        Statement (r.program.run full) full (fun n p m =>
          A * (extent n p m:ℝ)^(if full then (3501:ℝ)/1000 else 2996/1000)) := by
  obtain ⟨r,hr⟩ := Device.Image.exists_for 999
  have he : Synth.slack r.precision = 1/1000 := by rw [hr];norm_num [Synth.slack]
  have hε : (0:ℝ) < 1/1000 := by norm_num
  obtain ⟨A,hA,hc,h⟩ := r.complete he.le
  rw [he] at hc
  refine ⟨r,2*A*2,hr,by positivity,hc,by norm_num,fun full => ?_⟩
  obtain ⟨hs,hb,_,ht⟩ := h full
  refine ⟨hs,hb,ht.mono ?_⟩
  intro n p m
  rw [mul_assoc (2*A)]
  have hw := overall_cost hε full n p m
  rw [strict_exponent] at hw
  exact mul_le_mul_of_nonneg_left hw (by positivity)

end Rank2
