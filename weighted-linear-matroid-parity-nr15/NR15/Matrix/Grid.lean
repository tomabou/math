import NR15.Matrix.Select
import NR15.Matrix.Polar
import NR15.Matrix.Exponent

/-!
Choose the side u for the finite menu by doubling logFactor R / d + 1 times.
For every real upper bound R^a on a length n its integer class is ≤ da+1.
The user of the menu never pays to compute any real exponent.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Rect
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {d r n : ℕ} {a b c ε : ℝ}

def unit (d r : ℕ) : ℕ := 2^(logFactor r/d+1)

theorem unit_big (d r : ℕ) : 1 < unit d r :=
  one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)

theorem unit_covers (hd : 0 < d) (r : ℕ) : r ≤ (unit d r)^d := by
  have w : logFactor r + 1 ≤ (logFactor r/d+1)*d :=
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  have h : r + 2 < 2^(logFactor r + 1) := Nat.lt_pow_succ_log_self (by decide) _
  unfold unit
  rw [← pow_mul]
  exact (show r ≤ _ from (Nat.le_add_right r 2).trans h.le).trans
    (Nat.pow_le_pow_right (by decide) w)

theorem unit_bound (d : ℕ) (hr : 0 < r) : (unit d r)^d ≤ (2^d*3)*r := by
  have h : 2^logFactor r ≤ r + 2 := Nat.pow_log_le_self 2 (by omega)
  unfold unit
  rw [← pow_mul,add_mul,one_mul,add_comm,pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
    (Nat.div_mul_le_self (logFactor r) d)).trans (h.trans (by omega)))

theorem pay_unit {input : I → X} {R : I → ℕ} {T : I → ℝ}
    (b : Budget T) (pr : Paid F input R T)
    (le : ∀ i, (logFactor (R i):ℝ) ≤ T i) (d : ℕ) :
    Paid F input (fun i => unit d (R i)) T := by
  have z := pr.thenFixed (Fixed.var.scale (.int 1)) b
  have read := (z.congr (f:=fun i => (R i:ℤ)) (by intro; simp)).seq
    (paid_log F R b le)
  have terms := read.thenFixed ((Fixed.var.quot (.num d)).inc (.num 1)) b
  have big : ∀ i, T i ≤ (2:ℕ) * T i := by
    intro i
    exact le_mul_of_one_le_left (b.nonneg i) (by norm_num)
  apply Paid.grow (k:=2) _ (fun _ => le_rfl)
  apply pay_two_pow (b.grow big) (terms.mono big)
  intro i
  push_cast
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_le_self (logFactor (R i)) d)
  linarith [le i,b i]

theorem classify (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a)
    (an : (n:ℝ) ≤ (r:ℝ)^a) :
    (Nat.clog (unit d r) n:ℝ) ≤ (d:ℝ)*a+1 := by
  let u := unit d r
  have h : 1 < u := unit_big d r
  have hr' : (1:ℝ) ≤ u := by exact_mod_cast h.le
  have hu : (r:ℝ) ≤ (u:ℝ)^d := by exact_mod_cast unit_covers hd r
  have hh : (n:ℝ) ≤ (u:ℝ)^⌈(d:ℝ)*a⌉₊ := by
    have w := an.trans (rpow_le_rpow (by positivity) hu ha)
    rw [← rpow_natCast_mul (by positivity)] at w
    rw [← rpow_natCast]
    exact w.trans (rpow_le_rpow_of_exponent_le hr' (Nat.le_ceil _))
  have cls : Nat.clog u n ≤ ⌈(d:ℝ)*a⌉₊ :=
    (Nat.clog_le_iff_le_pow h).mpr (by exact_mod_cast hh)
  exact (Nat.cast_le.mpr cls).trans (Nat.ceil_lt_add_one (by positivity)).le

theorem scaled_cost {s : ℝ} (hd : 0 < d) (hr : 0 < r) (hs : 0 ≤ s)
    (ha : s ≤ (d:ℝ)*a) :
    (unit d r:ℝ)^s ≤ ((↑(2^d*3:ℕ):ℝ)^(s/d)) * (r:ℝ)^a := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  have f : (unit d r:ℝ)^d ≤ (↑(2^d*3:ℕ):ℝ)*r := by exact_mod_cast unit_bound d hr
  have p := rpow_le_rpow (by positivity) f (div_nonneg hs h.le)
  rw [← rpow_natCast_mul (by positivity),mul_div_cancel₀ _ h.ne',
    mul_rpow (by positivity) (by positivity)] at p
  exact p.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hr) ((div_le_iff₀ h).mpr (by linarith))) (by positivity))

end NR15.Rect
