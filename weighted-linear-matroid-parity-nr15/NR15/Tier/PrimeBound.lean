import NR15.Tier.PrimeArrival
import NR15.Flag.Repeat
/-! Work of the last unbuffered regime. Its excess parameter may
use any remaining positive fraction of the row exponent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Late
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open NR15.Flag
variable {δ ε : ℝ} {h b n C e : ℕ}


def major (h : ℕ) := 100*(h*h)
def constant (C : ℕ) := C*10^12*50001

theorem fuel (a : Station.Shape t h n b) :
    Station.fuel t h ≤ 50001*h*logFactor (200*n+major h) := by
  have m := a.rank
  have r : t.rows ≤ 200*n+major h := by unfold major;omega
  have l := Nat.mul_le_mul_left (50000*h) (logFactor_mono r)
  have y := Nat.le_mul_of_pos_right h (logFactor_pos (200*n+major h))
  have z := a.pos
  unfold Station.fuel
  rw [mul_assoc] at l ⊢
  rw [mul_assoc] at *
  omega

theorem basic (h : ℕ) :
    (↑(h*h:ℕ):ℝ)*h ≤ (major h:ℝ)^(3/2:ℝ) :=
  (cubic h).trans (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (by unfold major;omega)) (by norm_num))

theorem bound (a : Station.Shape t h n b) (y : 3/2+δ+ε ≤ σ)
    (l : (↑(e+2:ℕ):ℝ) ≤ ↑C*(major h:ℝ)^ε) :
    Station.allowance δ t h n e ≤ ↑(constant C)*Digit.rate σ 7 (major h) (200*n) := by
  let R := (major h : ℝ)
  let L := logFactor (200*n+major h)
  have s : 1 ≤ R := by
    have := a.pos
    unfold R
    exact_mod_cast (show 1 ≤ major h by exact Nat.succ_le_of_lt (show 0 < major h by unfold major; positivity))
  have u := Nat.cast_le (α:=ℝ) |>.mpr (fuel a)
  have g := Nat.cast_le (α:=ℝ) |>.mpr (logFactor_mono (Nat.le_add_right (200*n) (major h)))
  have p := mul_le_mul (mul_le_mul l u (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) g 6) (by positivity) (by positivity)
  have q := mul_le_mul_of_nonneg_left p
    (show 0 ≤ R^δ * ↑(10^12*(h*h)*n : ℕ) by unfold R; positivity)
  have v := mul_le_mul (basic h)
    (show (n:ℝ) ≤ (↑(200*n:ℕ):ℝ) by norm_cast; omega) (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_left v
    (show 0 ≤ ↑(constant C) * R^δ * R^ε * (L:ℝ)^7 by positivity)
  have f : R^(3/2:ℝ)*R^δ*R^ε ≤ R^σ := by
    rw [← Real.rpow_add (by linarith : 0 < R),← Real.rpow_add (by linarith : 0 < R)]
    exact Real.rpow_le_rpow_of_exponent_le s y
  have k := mul_le_mul_of_nonneg_right f (show 0 ≤ ↑(constant C)*(↑(200*n:ℕ):ℝ)*(L:ℝ)^7 by positivity)
  unfold Station.allowance Station.rate Digit.rate
  unfold L R at q w k
  rw [show 100*(h*h) = major h by rfl]
  unfold constant at w k ⊢
  push_cast at q w k ⊢
  linarith only [q,w,k]

end NR15.Digit.Late
