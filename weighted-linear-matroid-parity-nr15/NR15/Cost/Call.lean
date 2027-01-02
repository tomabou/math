import NR15.Cost.Gate

/-!
Conversion of the three root bands to one price per attempted cap.
A child receives the local integral gate returned by the scan in Gate.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Cost
open Real
variable {d r g : ℕ}

theorem selectGate_upper (d r g : ℕ) :
    (selectGate d r g:ℝ) ≤ √(r:ℝ)*√(g:ℝ) ∧
    (selectGate d r g:ℝ) ≤ (r:ℝ)^cutoff d := by
  unfold selectGate
  split
  · constructor <;> simp only [Nat.cast_zero] <;> positivity
  next hn =>
    split
    · obtain ⟨a,b⟩ := gate_upper d r 1
      have gp : 0 < g ∨ r = 0 := by
        by_cases z : g = 0
        · right
          simp [z] at hn
          exact hn
        · left; omega
      refine ⟨?_,b⟩
      rcases gp with h|rfl
      · exact a.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
          (Nat.cast_le.mpr h)) (by positivity))
      · simpa using a
    · exact gate_upper _ _ _

def rootRate (d : ℕ) (μ : ℝ) (r g : ℕ) : ℝ :=
  (r:ℝ) ^ (beta (d+1) - 1/2 + μ) * √(g:ℝ)

theorem rootRate_nonneg (d : ℕ) (μ : ℝ) (r g : ℕ) : 0 ≤ rootRate d μ r g := by
  unfold rootRate; positivity

theorem rootRate_mono {μ ν : ℝ} (hr : 0 < r) (le : μ ≤ ν) :
    rootRate d μ r g ≤ rootRate d ν r g := by
  unfold rootRate
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)) (by positivity)

theorem rate_setup (d g : ℕ) {μ : ℝ} (hr : 0 < r) (hm : 0 ≤ μ) :
    r * √(g:ℝ) ≤ rootRate d μ r g := by
  unfold rootRate
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ r by exact_mod_cast hr)
      (show (1:ℝ) ≤ beta (d+1)-1/2+μ by linarith [beta_gt (d+1)])

theorem rate_child {v : ℝ} (d : ℕ) {μ : ℝ} (hr : 0 < r) (hm : 0 ≤ μ)
    (p : 0 ≤ v) (fit : v ≤ selectGate d r g) :
    v ^ (beta d + μ) ≤ rootRate d μ r g := by
  obtain ⟨u,w⟩ := selectGate_upper d r g
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have q : 0 < beta d + μ - 1 := by linarith [beta_gt d]
  calc
    _ = v * v^(beta d+μ-1) := by
      conv => lhs; rw [show beta d+μ = 1 + (beta d+μ-1) by ring,
        rpow_add' p (by linarith),rpow_one]
    _ ≤ (√(r:ℝ)*√(g:ℝ)) * ((r:ℝ)^cutoff d)^(beta d+μ-1) :=
      mul_le_mul (fit.trans u) (rpow_le_rpow p (fit.trans w) q.le)
        (by positivity) (by positivity)
    _ = (r:ℝ)^(1/2+cutoff d*(beta d+μ-1)) * √(g:ℝ) := by
      rw [← rpow_mul (by positivity),sqrt_eq_rpow, rpow_add hp]
      ring
    _ ≤ rootRate d μ r g := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply rpow_le_rpow_of_exponent_le h1
      linarith only [beta_recursive d,mul_le_mul_of_nonneg_right (cutoff_le d) hm]

theorem rootRate_zero (d r g : ℕ) :
    rootRate d 0 r g = (r:ℝ)^(2-cutoff d) * √(g:ℝ) := by
  unfold rootRate
  rw [← beta_nonrecursive,show 5/2-cutoff d-1/2+0 = 2-cutoff d by ring]

theorem big_charge (d : ℕ) (hr : 0 < r) (hg : 0 < g) (gr : g ≤ 2*r) :
    √(r:ℝ) * (g*r / (gate d r g:ℝ)) ≤ 4 * rootRate d 0 r g := by
  have p : (0:ℝ) < gate d r g := by exact_mod_cast gate_pos hr hg
  have q : (0:ℝ) < r := by exact_mod_cast hr
  have t : (0:ℝ) < g := by exact_mod_cast hg
  have sq := sq_sqrt q.le
  have sg := sq_sqrt t.le
  have b : √(g:ℝ) ≤ 2 * √(r:ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq]
    refine ⟨by positivity,?_⟩
    norm_num
    exact_mod_cast (show g ≤ 4*r by omega)
  have lo := gate_lower d hr hg
  rcases min_le_iff.mp lo with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_setup d g hr le_rfl)
      (show (0:ℝ) ≤ 4 by norm_num))
    rw [← mul_div_assoc,div_le_iff₀ p]
    calc
      _ = (√(r:ℝ)*√(g:ℝ))*(r*√(g:ℝ)) := by
        conv => lhs; rw [← sg]
        ring
      _ ≤ (2*gate d r g)*(r*√(g:ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 4*(r*√(g:ℝ))*gate d r g := by
        linarith only [show 0 ≤ gate d r g*(r*√(g:ℝ)) by positivity]
  · rw [rootRate_zero, ← mul_div_assoc, div_le_iff₀ p]
    have im : (r:ℝ)^(2-cutoff d)*(r:ℝ)^cutoff d = (r:ℝ)^2 := by
      rw [← rpow_add q,sub_add_cancel,rpow_two]
    calc
      _ = √(g:ℝ) * (√(r:ℝ) * √(g:ℝ)*r) := by
        conv => lhs; rw [← sg]
        ring
      _ ≤ 2*√(r:ℝ) * (√(r:ℝ) * √(g:ℝ)*r) :=
        mul_le_mul_of_nonneg_right b (by positivity)
      _ = 2 * ((r:ℝ)^(2-cutoff d)*√(g:ℝ)) * (r:ℝ)^cutoff d := by
        calc
          _ = 2 * (r:ℝ)^2 * √(g:ℝ) := by
            calc
              _ = 2 * (√(r:ℝ))^2 * (r:ℝ) * √(g:ℝ) := by ring
              _ = _ := by rw [sq]; ring
          _ = _ := by rw [← im];ring
      _ ≤ 2 * ((r:ℝ)^(2-cutoff d)*√(g:ℝ)) * (2*gate d r g) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

end NR15.Cost
