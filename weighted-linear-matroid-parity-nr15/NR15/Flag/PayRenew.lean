import NR15.Flag.Light

/-! A full compression is used when there are sufficiently few exported
moves, and at boundaries between the cheaper blocks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {m : Chart.Marks F} {δ : ℝ} {h n q : ℕ}

def bill (δ : ℝ) (h n q : ℕ) :=
  ((40*(h*h):ℕ):ℝ)^δ * ((1000000000 * (h*h) * n * q * (logFactor (200*n))^2 : ℕ):ℝ)

theorem bound (a : 0 < h) (b : h ≤ q*q) (δ : ℝ) (n : ℕ) :
    41020*Rounds.trimmedPage δ (40*(h*h)) (200*n) ≤ bill δ h n q := by
  have h0 : 0 < ((40*(h*h):ℕ):ℝ) := by positivity
  set s := ((40*(h*h):ℕ):ℝ)
  have k : s^(1/4:ℝ) ≤ 3*q := by
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg h0.le _) (by positivity) (show (0:ℝ)<4 by norm_num),
      ← Real.rpow_mul h0.le]
    norm_num
    have b' : s ≤ 3^4*(q:ℝ)^4 := by
      have u := Nat.mul_le_mul b b
      have v : 40*(h*h) ≤ (3:ℕ)^4*q^4 := by nlinarith only [u,Nat.zero_le (q^4)]
      unfold s
      exact_mod_cast v
    convert b' using 1 <;> norm_num <;> ring
  have z : s^(9/4+δ-1) ≤ s^δ * s * (3*q) := by
    rw [show 9/4+δ-1 = δ+1+1/4 by ring,Real.rpow_add h0,Real.rpow_add h0,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left k (by positivity)
  unfold Rounds.trimmedPage bill
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (WideChoice.use_plain _ _ _) (by positivity)) (by positivity)).trans ?_
  unfold wideTime
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right z (by positivity)) (by positivity)) (by positivity)).trans ?_
  push_cast
  unfold s
  push_cast
  ring_nf
  gcongr
  norm_num

theorem Allowed.room (a : Allowed t s u) (r : t.rows ≤ h*h) (p : t.pairs + h*h ≤ n)
    (z : Small s (200*n)) :
    Rounds.ArchiveSpace (40*(h*h)) (200*n) (Digit.width s) (Digit.height s)
      (tickets (board s)) (Roll.depth (unroll (board s))) := by
  have g : Digit.height s ≤ 2*t.rows := a.initial.rows
  have w : Digit.width s ≤ 2*(t.pairs+t.rows) := a.initial.span
  have k := t.bounds
  exact ⟨by omega,by omega,by omega,by omega,z.mass,z.lengths⟩

theorem Allowed.lag_le (a : Allowed t s u) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    lag s ≤ logFactor (200*n) := by
  have g : Digit.height s ≤ 2*t.rows := a.initial.rows
  have k := t.bounds
  exact logFactor_mono (by omega)

theorem Allowed.rate (a : Allowed t s u) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
    (z : Small s (200*n)) (b : h ≤ q*q) (d : 0 < δ) :
    time δ t s ≤ bill δ h n q := by
  have k := t.bounds
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e] at r;omega)
  exact ((a.room r p z).hand d (p:=t.pairs) (m:=t.rows) (by omega)).trans (bound hh b _ n)

end NR15.Flag.Renew

