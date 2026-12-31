import Rank2.Precision.Theorem
import Rank2.Program

/-! Fix the slack index rather than just showing it exists. On a
fixed aspect range the single exponent is visibly below three. -/
set_option autoImplicit false
namespace Rank2.Synth
open Pencil Polynomial

theorem fixed_slack : slack 999 = (1:ℝ)/1000 := by norm_num [slack]

theorem strict_of (hc : Covered 999) {C : ℝ} (hC : 0 < C) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ (2996:ℝ)/1000 < 3 ∧
      ∀ (n p m : ℕ) (full : Bool), (extent n p m : ℝ) ≤ C*width m →
      let q := program 999 n p m full
      Normal.Simple (2+n+p+m) q ∧
      (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : K → ℕ),
        let R := q.run g a
        R.val.1 = rank a (Support.all m) ∧
        R.work ≤ q.longest ∧ (q.longest:ℝ) ≤ D*(width m:ℝ)^(if full then (3501:ℝ)/1000 else (2996:ℝ)/1000) ∧
        (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) ∧
      (∀ a : Data n p m ℚ, Precision.Covers q a (P.eval (Precision.binaryLength a))) := by
  obtain ⟨D,P,hD,H⟩ := (program_rate_of hc fixed_slack.le).execution
  let α : ℝ := 9/4+1/1000
  refine ⟨D*(C^α+1),P,by positivity,by norm_num,fun n p m full hN => ?_⟩
  obtain ⟨hs,hq,hb⟩ := H n p m full
  refine ⟨hs,fun K _ _ a g => ?_,hb⟩
  obtain ⟨hr,hu,hw,ho⟩ := hq K a g
  refine ⟨hr,hu,hw.trans ?_,ho⟩
  let β : ℝ := if full then 3501/1000 else 2996/1000
  have he : (if full then (7:ℝ)/2 else 599/200)+1/1000 = β := by
    cases full <;> norm_num [β]
  have ha : α ≤ β := by cases full <;> norm_num [α,β]
  have hu := Real.rpow_le_rpow (by positivity) hN (show 0 ≤ α by unfold α;positivity)
  rw [Real.mul_rpow hC.le (by positivity)] at hu
  have hv := Real.rpow_le_rpow_of_exponent_le (Assembly.width_one m) ha
  rw [he,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hu.trans (mul_le_mul_of_nonneg_left hv (by positivity))) le_rfl) hD.le

end Rank2.Synth
