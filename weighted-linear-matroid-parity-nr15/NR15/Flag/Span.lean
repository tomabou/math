import NR15.Matrix.Dynamic
import NR53.PartialProgram

/-! A1 and A2 use a single batch of outer products. If r = h² and
k ≤ h² is their count, the output layer and *all* chronological
readings have the same budget n h s, for h ≤ s and h k ≤ s².
In the bounded height case k ≤ h H + w, take s = h ⌈√H⌉ + w.
This removes a second recursion limited to exceptional corrections. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {h k s H w n : ℕ} {δ z : ℝ}

structure Limits (h k s : ℕ) : Prop where
  big : 2 ≤ h
  inner : k ≤ h*h
  outer : h ≤ s
  span : h*k ≤ s*s

def width (h k : ℕ) := log (max h k : ℕ) / log (h:ℝ)
def fee (δ : ℝ) (h s n : ℕ) := (h:ℝ)*s*n*(h:ℝ)^δ

theorem bounded_U (l : 1 ≤ z) (u : z ≤ 2) :
    U 2 2 z ≤ 3 + (1 + z)/2 := by
  rw [U,ite_eq_left (le_min u u),benchmark,max_eq_left (by linarith)]
  have a : (0:ℝ) < 4*2*2*z := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ a]
  nlinarith

namespace Limits
variable (v : Limits h k s)
include v

theorem pos : 0 < h := lt_of_lt_of_le (by decide : 0 < 2) v.big

theorem gt : (1:ℝ) < h := by exact_mod_cast v.big

theorem fit : max h k ≤ h*h := max_le (Nat.le_mul_of_pos_left _ v.pos) v.inner

theorem raised : (h:ℝ)^(width h k) = (max h k:ℕ) := by
  have l : (0:ℝ) < (max h k:ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le v.pos (le_max_left ..))
  rw [width,rpow_def_of_pos (zero_lt_one.trans v.gt),mul_div_cancel₀ _ (log_pos v.gt).ne',
    exp_log l]

theorem low : 1 ≤ width h k := by
  rw [← rpow_le_rpow_left_iff v.gt,v.raised,rpow_one]
  exact Nat.cast_le.mpr (le_max_left ..)

theorem upper : width h k ≤ 2 := by
  rw [← rpow_le_rpow_left_iff v.gt,v.raised,rpow_two,pow_two]
  exact_mod_cast v.fit

theorem short : (h:ℝ)^((1 + width h k)/2) ≤ s := by
  have l : h * max h k ≤ s*s := by
    rcases le_total h k with d|d
    · rw [max_eq_right d]; exact v.span
    · rw [max_eq_left d]; exact Nat.mul_le_mul v.outer v.outer
  have a : (0:ℝ) < h := zero_lt_one.trans v.gt
  have m : ((h:ℝ)^((1+width h k)/2))^2 ≤ (s:ℝ)^2 := by
    rw [← rpow_mul_natCast a.le]
    norm_num only [Nat.cast_ofNat,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    rw [rpow_add a,rpow_one,v.raised,pow_two]
    exact_mod_cast l
  exact le_of_sq_le_sq m (by positivity)

theorem rectangle (δ : ℝ) :
    (h:ℝ)^(U 2 2 (width h k)+δ) ≤ fee δ h s (h*h) := by
  have a := zero_lt_one.trans v.gt
  rw [rpow_add a]
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le v.gt.le
    (bounded_U v.low v.upper)) (rpow_nonneg a.le δ)).trans ?_
  unfold fee
  rw [rpow_add a,show (h:ℝ)^(3:ℝ) = (h:ℝ)^3 by norm_cast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left v.short (by positivity : 0 ≤ (h:ℝ)^3)).trans_eq
    (by push_cast; ring)


theorem inner_rate (a : 0 < δ) :
    (k:ℝ)^(5/4+δ/2) ≤ h*(s:ℝ)*(h:ℝ)^δ := by
  have e := zero_lt_one.trans v.gt
  have c : (k:ℝ) ≤ (h:ℝ)^(width h k) :=
    (Nat.cast_le.mpr (le_max_right h k)).trans_eq v.raised.symm
  apply (rpow_le_rpow (Nat.cast_nonneg _) c (by positivity : 0 ≤ 5/4+δ/2)).trans
  rw [← rpow_mul e.le]
  have u : width h k * (5/4+δ/2) ≤ 1+(1+width h k)/2+δ := by
    nlinarith [v.upper]
  apply (rpow_le_rpow_of_exponent_le v.gt.le u).trans
  rw [rpow_add e,rpow_add e,rpow_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v.short e.le) (by positivity)

theorem reads (a : 0 < δ) (n : ℕ) :
    WideChoice.tariff (9/4+δ/2) k n ≤ fee δ h s n := by
  apply (WideChoice.use_plain ..).trans
  rw [wideTime,show (9:ℝ)/4+δ/2-1 = 5/4+δ/2 by ring]
  exact (mul_le_mul_of_nonneg_right (v.inner_rate a) (Nat.cast_nonneg n)).trans_eq
    (by rw [fee]; ring)

theorem area (a : 0 ≤ δ) (n : ℕ) :
    ((h*h:ℕ):ℝ)*n ≤ fee δ h s n := by
  have e : ((h*h:ℕ):ℝ) ≤ (h:ℝ)*s := by
    exact_mod_cast Nat.mul_le_mul_left _ v.outer
  exact (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg n)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_rpow v.gt.le a))

theorem logs (a : 0 ≤ δ) :
    (logFactor h:ℝ) ≤ fee δ h s (h*h) := by
  have t := Nat.log_lt_self (b:=2) (show h+2 ≠ 0 by omega)
  have c : logFactor h ≤ h*h := by
    have := v.big
    unfold logFactor
    nlinarith
  exact (Nat.cast_le.mpr c).trans ((le_mul_of_one_le_left (by positivity)
    (Nat.one_le_cast.mpr (Nat.mul_pos v.pos v.pos))).trans (v.area a _))

end Limits

/-- The condition only uses the counts of ordinary and arbitrary
operations. There is no assumption about their interleaving. -/
theorem short_limits (a : 2 ≤ h) (o : k ≤ h*h) (t : k ≤ h*H + w)
    (p : 0 < n) (d : H ≤ n*n) : Limits h k (h*n+w) := by
  refine ⟨a,o,(Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_right ..),?_⟩
  calc
    h*k ≤ h*(h*(n*n)+w) := Nat.mul_le_mul_left _
      (t.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ d) _))
    _ ≤ (h*n+w)*(h*n+w) := by
      have l := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right h p)
      linarith only [l,Nat.zero_le (h*n*w),Nat.zero_le (w*w)]

theorem long_limits (a : 2 ≤ h) (o : k ≤ h*h)
    (d : h ≤ n*n) (p : 0 < n) : Limits h k (h*n) := by
  simpa using short_limits (w:=0) a o (by simpa) p d

end NR15.Flag.Panel

