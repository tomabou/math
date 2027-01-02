import NR15.Tier.PaletteCost
import NR53.Digits

/-! Uniform O3 budget in the original black and total dimensions. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53
variable {F : Type} [Field F]

def work (x : Input F) (n : ℕ) : ℝ :=
  ((n:ℝ)+width x) * (width x:ℝ)^(3/2:ℝ) * (logFactor (limit x):ℝ)^5

theorem small_log {n p : ℕ} (h : n ≤ (p+2)^5) :
    Nat.log 2 n + 1 ≤ 10*logFactor p := by
  have t : p+2 < 2^(logFactor p+1) := Nat.lt_pow_succ_log_self (by decide) _
  have u : n < 2^((logFactor p+1)*5) := by
    rw [pow_mul]
    exact h.trans_lt (Nat.pow_lt_pow_left t (by decide))
  have q : Nat.log 2 n < (logFactor p+1)*5 := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    exact Nat.log_lt_of_lt_pow hn u
  have := logFactor_pos p
  omega

theorem sizes (x : Input F) :
    4 * width x ≤ (limit x+2)^5 ∧
    (even x).pairs+1+(2*black x+3)^2 ≤ (limit x+2)^5 := by
  change 4*(black x+1) ≤ (limit x+2)^5 ∧
    limit x+1+(2*black x+3)^2 ≤ (limit x+2)^5
  have g : black x ≤ limit x := Nat.le_add_right _ _
  have h := Nat.pow_le_pow_left (show 2*black x+3 ≤ 2*limit x+3 by omega) 2
  constructor <;> nlinarith [Nat.zero_le ((limit x)^5),Nat.zero_le ((limit x)^4),
    Nat.zero_le ((limit x)^3)]

theorem cap_bound (x : Input F) :
    cap x ≤ 10000*width x*logFactor (limit x)^2 := by
  let w := width x
  let l := logFactor (limit x)
  have p : 1 ≤ l := logFactor_pos _
  have h : Nat.log 2 (4*w)+1 ≤ 10*l := small_log (sizes x).1
  have g : depth x ≤ 10*l := (depth_bound x).trans (small_log (sizes x).2)
  calc
    cap x ≤ 20*w+2*(10*l*(2*(4*(4*w*(10*l))+4*w))+w) := by
      unfold cap Compare.allowance
      gcongr
    _ ≤ 10000*w*l^2 := by
      have q : w ≤ w*l := Nat.le_mul_of_pos_right _ p
      have r : w*l ≤ w*l*l := Nat.le_mul_of_pos_right _ p
      nlinarith

theorem group_bound_real (x : Input F) :
    groupTime x ≤ (10000:ℝ)^3 * (width x * (width x:ℝ)^(3/2:ℝ)) *
      (logFactor (limit x):ℝ)^5 := by
  let w : ℝ := width x
  let l : ℝ := logFactor (limit x)
  have p : 0 < w := by unfold w; exact_mod_cast width_pos x
  have q : 0 < l := by unfold l; exact_mod_cast (logFactor_pos (limit x) : 0 < _)
  have e : (cap x:ℝ) ≤ 10000*w*l^2 := by unfold w l; exact_mod_cast cap_bound x
  apply le_trans (Real.rpow_le_rpow (by positivity) e (by norm_num : (0:ℝ) ≤ 5/2))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  have c : (10000:ℝ)^(5/2:ℝ) ≤ 10000^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have a : w^(5/2:ℝ) = w*w^(3/2:ℝ) := by
    rw [show (5/2:ℝ) = 1+3/2 by norm_num,Real.rpow_add p,Real.rpow_one]
  have b : (l^2)^(5/2:ℝ) = l^5 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul q.le]
    norm_num
  rw [a,b]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity)

theorem eval_bound (x : Input F) (n : ℕ) :
    evalTime x n ≤ ((2*10000^3:ℕ):ℝ)*work x n := by
  let w := width x
  let k := groups n w
  have e : ((k:ℝ)+1)*w ≤ 2*((n:ℝ)+w) := by
    have h := (group_bound n (width_pos x)).1
    exact_mod_cast (show (k+1)*w ≤ 2*(n+w) by rw [Nat.succ_mul]; unfold k w; omega)
  unfold evalTime
  apply le_trans (mul_le_mul_of_nonneg_left (group_bound_real x) (by positivity))
  unfold work
  push_cast
  unfold k w at e
  have g := mul_le_mul_of_nonneg_right e (by positivity :
    0 ≤ (10000:ℝ)^3*(width x:ℝ)^(3/2:ℝ)*(logFactor (limit x):ℝ)^5)
  linarith only [g]

end NR15.Tier.Builder
