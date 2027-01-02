import NR15.Cost.Total

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

variable {σ : ℝ}

open Cost Real
variable {d r g : ℕ} {μ τ : ℝ}

structure Safe (d : ℕ) (σ μ : ℝ) : Prop where
  high : beta d ≤ σ
  slack : cutoff d * (σ - beta d) < μ

namespace Safe
variable (q : Safe d σ μ)
include q

theorem gt : 3/2 < σ := (beta_gt _).trans_le q.high
theorem pos : 0 < μ :=
  lt_of_le_of_lt (mul_nonneg (cutoff_pos _).le (sub_nonneg.mpr q.high)) q.slack
theorem split : ∃ τ, 0 < τ ∧ cutoff d * (σ - beta d) + τ < μ :=
  ⟨(μ - cutoff d * (σ - beta d))/2,by linarith [q.slack],by linarith [q.slack]⟩

theorem rate (hr : 0 < r) {v : ℝ} (p : 0 ≤ v) (fit : v ≤ selectGate d r g)
    (h : cutoff d * (σ - beta d) ≤ τ) : v^σ ≤ rootRate d τ r g := by
  have e := selectGate_upper d r g
  have t := sub_nonneg.mpr q.high
  have x := q.gt
  have m : v^(beta d) ≤ rootRate d 0 r g := by
    simpa using rate_child d hr le_rfl p fit
  have y := Real.rpow_le_rpow p (fit.trans e.2) t
  rw [← Real.rpow_mul (by positivity)] at y
  have z := y.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr : (1:ℝ) ≤ r) h)
  rw [show σ = beta d + (σ - beta d) by ring, Real.rpow_add' p (by linarith)]
  refine (mul_le_mul m z (by positivity) (rootRate_nonneg ..)).trans ?_
  unfold rootRate
  rw [add_zero,Real.rpow_add (by exact_mod_cast hr : (0:ℝ) < r)]
  exact le_of_eq (by ring)

end Safe


end NR15.Boot
