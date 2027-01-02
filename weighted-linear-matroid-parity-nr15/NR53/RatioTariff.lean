import NR53.RatioPrice

/-! The padded option is available when the ambient square exponent exceeds nine quarters. All other clients retain the original tariff. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

def slope (s : ℝ) := if 9/4 < s then s-1/12 else s

def tariff (s : ℝ) (n t : ℕ) := min (wideTime s n t) (price (slope s) n t)

theorem slope_le (s : ℝ) : slope s ≤ s := by unfold slope;split <;> linarith
theorem slope_gt (h : 2 < s) : 2 < slope s := by unfold slope;split <;> linarith
theorem slope_ge (h : 2 ≤ s) : 2 ≤ slope s := by unfold slope;split <;> linarith

theorem use_plain (s : ℝ) (n t : ℕ) : tariff s n t ≤ wideTime s n t := min_le_left _ _
theorem use_long (s : ℝ) (n t : ℕ) : tariff s n t ≤ price (slope s) n t := min_le_right _ _

theorem plain_only (e : ¬ 9/4 < s) (n t : ℕ) : tariff s n t = wideTime s n t := by
  rw [tariff,slope,ite_eq_right e,min_eq_left]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (old _ _)) (by positivity)

theorem nonneg (s : ℝ) (n t : ℕ) : 0 ≤ tariff s n t := by
  unfold tariff price wideTime
  positivity

theorem increase (h : 2 ≤ s) (a : n ≤ m) (b : t ≤ w) :
    tariff s n t ≤ tariff s m w := by
  refine min_le_min ?_ (mono (slope_ge h) a b)
  exact (wide_mono a h).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by positivity))

theorem cover (p : 0 < n) (h : 2 ≤ s) : (n:ℝ)*t ≤ tariff s n t :=
  le_min (wide_cover p h) (area (slope_ge h) p le_rfl (old ..)).2.2

theorem box (p : 0 < n) (v : 0 < t) (h : 2 ≤ s) {a b : ℕ} (u : a ≤ n) (w : b ≤ t) :
    (a:ℝ) ≤ tariff s n t ∧ (b:ℝ) ≤ tariff s n t ∧ (a:ℝ)*b ≤ tariff s n t :=
  box_le p v u w (cover p h)

theorem enough_time {n t : I → ℕ} (p : ∀ i, 0 < n i) (q : ∀ i, n i ≤ t i)
    (h : 2 ≤ s) : Budget (fun i => tariff s (n i) (t i)) :=
  ((Budget.of_nat p).mul (Budget.of_nat (n:=t) (fun i => (p i).trans_le (q i)))).grow
    (fun i => cover (p i) h)

end NR53.WideChoice
