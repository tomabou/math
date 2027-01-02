import NR15.Tier.StudyReviveCost
/-! A single stationary restart and the long trial use fixed
fractions of the same rank and area bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {I : Type*} {δ : ℝ} {T : I → Stage F} {X : I → Digit.Frame F}

def radius (t : Stage F) := Nat.sqrt t.rows + 1
def high (t : Stage F) := 40 * (radius t * radius t)
def volume (t : Stage F) := 200 * span t

theorem radius_bound (t : Stage F) : t.rows ≤ radius t * radius t ∧
    radius t * radius t ≤ 4*t.rows ∧ t.pairs + radius t * radius t ≤ span t := by
  have h := Nat.sqrt_le t.rows
  have k := Nat.sqrt_le_self t.rows
  have z := t.bounds
  refine ⟨(Nat.lt_succ_sqrt _).le,?_⟩
  unfold radius span
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem high_bound (t : Stage F) : 1 ≤ high t ∧ high t ≤ 72000*t.x.rows ∧
    volume t ≤ 72000*t.x.pairs := by
  have u := radius_bound t
  have w := sup t
  have z := t.bounds
  unfold high volume
  omega

theorem scaled_lag (t : Stage F) {k : ℕ} (v : 1 ≤ k) :
    logFactor (volume t) ≤ 72001 * t.limit k := by
  refine (logFactor_scale ((high_bound t).2.2.trans (Nat.mul_le_mul_left _
    (Nat.le_add_right _ t.x.rows)))).trans ?_
  exact Nat.mul_le_mul_left _ (le_self_pow₀ (logFactor_pos _) (by omega : k ≠ 0))

theorem cubic (h : ℕ) :
    (↑(h*h:ℕ):ℝ)*h ≤ (↑(40*(h*h):ℕ):ℝ)^(3/2:ℝ) := by
  have e : (↑(h*h:ℕ):ℝ)^(3/2:ℝ) = (↑(h*h:ℕ):ℝ)*h := by
    push_cast
    rw [← pow_two,← Real.rpow_natCast_mul (by positivity)]
    norm_num
    ring
  exact e.ge.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by norm_num))

theorem scaled_bill (h n : ℕ) (δ : ℝ) (k : 0 < h) :
    Renew.bill δ h n h ≤
      1000000000 * Digit.rate (3/2+δ) 2 (40*(h*h)) (200*n) := by
  let r := (↑(40*(h*h):ℕ):ℝ)
  have w := mul_le_mul (mul_le_mul (cubic h)
    (show (n:ℝ) ≤ (↑(200*n:ℕ):ℝ) by norm_cast;omega) (by positivity) (by positivity))
    (show (logFactor (200*n):ℝ)^2 ≤ (logFactor (200*n+40*(h*h)):ℝ)^2 from
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono (Nat.le_add_right _ _))) _)
    (by positivity) (by positivity)
  have q := mul_le_mul_of_nonneg_left w (show 0 ≤ 1000000000*r^δ by unfold r;positivity)
  have y : r^(3/2+δ:ℝ) = r^(3/2:ℝ)*r^δ := by
    exact Real.rpow_add (by unfold r;positivity) _ _
  unfold Renew.bill Digit.rate
  unfold r at y q
  rw [y]
  push_cast at q ⊢
  linarith

end NR15.Tier.Study
