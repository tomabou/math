import NR53.Boundary

/-! Absorb constant changes of dimension into a digit budget. -/
set_option autoImplicit false
namespace NR53
open Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m n k : ℕ} {ε : ℝ}

theorem logFactor_scale (l : m ≤ k*n) : logFactor m ≤ (k+1)*logFactor n := by
  have h : k < 2^k := Nat.lt_two_pow_self
  have p : 0 < 2^k := by positivity
  have a : m+2 ≤ 2^k*(n+2) := by
    have := Nat.mul_le_mul_right n h.le
    rw [Nat.mul_add]; omega
  have b : n+2 < 2^(logFactor n+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have t := a.trans_lt (Nat.mul_lt_mul_of_pos_left b p)
  rw [← pow_add] at t
  have s : logFactor m < k+(logFactor n+1) := Nat.log_lt_of_lt_pow (by omega) t
  have u := Nat.mul_le_mul_left k (logFactor_pos n)
  rw [add_mul]; omega

theorem wide_scale (s : ℝ) (hs : 2 ≤ s) {a b r t : ℕ}
    (l : a ≤ k*r) (h : b ≤ k*t) :
    wideTime s a b ≤ (k:ℝ)^s * wideTime s r t := by
  by_cases p : k = 0
  · have z : b = 0 := by simpa [p] using h
    simp [wideTime,z,p,Real.zero_rpow (by linarith : s ≠ 0)]
  have e : (k:ℝ)^s = (k:ℝ)^(s-1)*k := by
    rw [← Real.rpow_add_one (by positivity : (k:ℝ) ≠ 0),sub_add_cancel]
  calc
    _ ≤ wideTime s (k*r) (k*t) := (wide_mono l hs).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))
    _ = _ := by
      unfold wideTime
      rw [Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),e]
      ring

namespace Phase
variable {d : ℕ}

omit [Field F] [DecidableEq F] in
theorem extend_log (i : Active F) :
    allowance ε d i * (logFactor (size i):ℝ) = allowance ε (d+1) i := by
  rw [allowance,allowance,pow_succ,mul_assoc]

omit [Field F] [DecidableEq F] in
theorem pack_bound (hε : 0 < ε) (d k : ℕ) (i : Active F) (y : NR53.Bundle F)
    (a : y.cap ≤ k*i.val.rows) (b : y.span ≤ k*width i) :
    NR53.Bundle.fullRate ((9:ℝ)/4+ε) y ≤
      ((k:ℝ)^((9:ℝ)/4+ε)*((k:ℝ)+1)) * allowance ε (d+1) i := by
  have u : y.m ≤ k * size i := (le_trans (by unfold NR53.Bundle.cap; omega) a).trans
    (Nat.mul_le_mul_left k (Nat.le_add_left _ _))
  have l : (logFactor y.m:ℝ) ≤ ((k:ℝ)+1)*logFactor (size i) := by
    exact_mod_cast logFactor_scale u
  have p := wide_scale ((9:ℝ)/4+ε) (by linarith) a b
  have q := p.trans (mul_le_mul_of_nonneg_left (covers (ε := ε) i d) (by positivity))
  rw [← extend_log]
  apply (mul_le_mul q l (by positivity) (by unfold allowance; positivity)).trans
  exact le_of_eq (by ring)

end Phase
end NR53
