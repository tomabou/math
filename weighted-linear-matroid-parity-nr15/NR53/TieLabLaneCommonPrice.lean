import NR53.TieLabLaneStock
import NR53.SweepRect
import NR53.TieLabLaneJoint
import NR53.TieLabLaneBound

/-! Each period consists of a bounded rectangle and its dynamically grouped column blocks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

section
variable (y : Trip F) (v : I → Trip F) (p : 0 < δ)
open Period.Stock

section

theorem Trip.blocks :
    Held.Online.Flex.Mass.portions y.K y.block (4*(2*y.distance)+2)*(y.K*y.W)*(logFactor y.W)^3 ≤
      y.periods*((4*y.u^12)*(4*y.N))*(5*logFactor y.N)^3 :=
  Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _)
    (Nat.mul_le_mul y.rank_cap y.wide_cap)) (Nat.pow_le_pow_left
      (logFactor_scale (k:=4) y.wide_cap) _)

include p
theorem Trip.motion :
    moveTime δ y.K y.W y.block (4*(2*y.distance)+2) ≤
      2000*(y.periods:ℝ)*Meter.price δ y.u y.N 12 1 := by
  have t := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr y.block_sq) p.le
  refine (mul_le_mul t (Nat.cast_le.mpr y.blocks) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  unfold Meter.price Interval.rate Route.multiplier
  push_cast
  ring

end

/-! An envelope for the trial service including the setup of its live axes. -/
section

include p
theorem Trip.base :
    (y.u:ℝ)^12*y.N ≤ Meter.price δ y.u y.N 12 1 := by
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) y.N)
    (one_le_pow₀ (n:=2) (Nat.one_le_cast (α:=ℝ) |>.mpr (logFactor_pos y.N)))
  have c := b.trans (Meter.rate_basic y.positive p.le)
  have d := (Nat.one_le_cast (α:=ℝ)).mpr (logFactor_pos y.N)
  unfold Meter.price
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans c)) d)

theorem Trip.fees :
    Window.fee δ y.job y.K y.W y.block (2*y.distance) ≤
      2004*(y.periods:ℝ)*Meter.price δ y.u y.N 12 1 := by
  have l := y.base p
  have m := l.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ (y.u:ℝ)^12*y.N).trans l)
    (Nat.one_le_cast.mpr y.periods_pos))
  have d := add_le_add y.work (y.motion p)
  exact d.trans (by linarith only [m])

end

/-! The prefix bounds the extent independently of the input weights. -/
section

theorem Trip.extent_le (h : y.distance ≤ 15000*y.x.1.rows*logFactor y.x.1.rows) :
    logFactor y.distance ≤ 12*logFactor y.N := by
  have a : logFactor y.distance ≤ 4*logFactor (2*y.N) := by
    apply Launch.log_square
    have l := Nat.mul_le_mul_left (15000*y.x.1.rows) (Front.Pulse.log_linear y.x.1.rows)
    have z : 100*y.x.1.rows ≤ y.N := by have := y.scope.count;omega
    exact (Nat.add_le_add_right (h.trans l) 2).trans
      (le_trans (by nlinarith [Nat.le_mul_of_pos_right y.x.1.rows y.scope.starts.pos] : 15000*y.x.1.rows*(y.x.1.rows+1)+2 ≤
        (2*(100*y.x.1.rows)+2)^2)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _) 2))
  have t := logFactor_scale (k:=2) (n:=y.N) le_rfl
  omega

include p
theorem Trip.basic_le (h : y.distance ≤ 15000*y.x.1.rows*logFactor y.x.1.rows) :
    y.basicTime δ ≤ 192384*(y.periods:ℝ)*Meter.price δ y.u y.N 12 2 := by
  have b : (logFactor y.distance:ℝ) ≤ 12*logFactor y.N := by
    exact_mod_cast y.extent_le h
  have z := mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 8)) (y.fees p)
    (zero_le_one.trans (Window.one ..)) (by positivity)
  refine z.trans_eq ?_
  unfold Meter.price
  ring

end

end

/-! Report every payment in the same units at a common upper dimension. -/
section
open Period.Stock
variable {i j r n l m : ℕ}

def rate (δ : ℝ) (u N i : ℕ) := Interval.rate δ u N * (logFactor N:ℝ)^i
def price (δ : ℝ) (u N i m : ℕ) := (m:ℝ)*rate δ u N i

theorem rate_pos : 0 ≤ rate δ u N i := by
  unfold rate Interval.rate Route.multiplier
  positivity

theorem price_pos : 0 ≤ price δ u N i m := mul_nonneg (by positivity) rate_pos

theorem price_add : price δ u N i (n+m) = price δ u N i n + price δ u N i m := by
  rw [price,Nat.cast_add,add_mul]
  rfl

theorem price_le (w : n ≤ m) : price δ u N i n ≤ price δ u N i m :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w) rate_pos

theorem price_power : Meter.price δ u N j i = price δ u N i (u^j) := by
  rw [price,rate,Nat.cast_pow,← mul_assoc]
  rfl

theorem rate_mono (p : 0 < δ) (a : n ≤ N) (w : j ≤ i) :
    rate δ u n j ≤ rate δ u N i :=
  mul_le_mul (Interval.rate_mono p le_rfl a)
    ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono a)) j).trans
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr (logFactor_pos _)) w))
    (by positivity) (by unfold Interval.rate Route.multiplier; positivity)

/-! Every wall-clock counter is paid from its own band ledger. -/
theorem price_mono (p : 0 < δ) (a : n ≤ N) (w : j ≤ i) (g : m ≤ r) :
    price δ u n j m ≤ price δ u N i r :=
  (price_le g).trans (mul_le_mul_of_nonneg_left (rate_mono p a w) (by positivity))

theorem guard_rate (p : 0 < δ) (a : n ≤ N) (w : j+1 ≤ i) :
    Guard.rate δ u n j m ≤ price δ u N i m := by
  unfold Guard.rate Guard.basic
  rw [mul_assoc]
  exact price_mono p a w le_rfl

theorem guard_basic (p : 0 < δ) (a : n ≤ N) :
    Guard.basic δ u n m ≤ price δ u N i m := by
  have t : Guard.basic δ u n m = price δ u n 0 m := by simp [price,rate,Guard.basic]
  rw [t]
  exact price_mono p a (Nat.zero_le _) le_rfl

theorem guard_bill (p : 0 < δ) (a : n ≤ N) (w : j+1 ≤ i)
    (k : 0 < n) (s : 0 < u) (l : 0 < m) :
    Guard.bill δ u n j m ≤ 2*price δ u N i m := by
  have t := (Interval.price_low s k p.le l).trans (guard_basic (i:=i) p a)
  exact (add_le_add t (guard_rate p a w)).trans_eq (two_mul _).symm

/-! A constant change of row capacity costs at most a constant factor. -/
theorem rank_factor (p : 0 < δ) (t : δ ≤ 1/2) (q : 0 < u) (b : k ≤ 4*u^12) :
    (k:ℝ)^((3:ℝ)/2+δ) ≤ 16*((u^12:ℕ):ℝ)^δ*((u^20:ℕ):ℝ) := by
  have r : (k:ℝ) ≤ 4*((u^12:ℕ):ℝ) := by exact_mod_cast b
  have f : (4:ℝ)^((3:ℝ)/2+δ) ≤ 16 := by
    rw [show (16:ℝ) = 4^(2:ℕ) by norm_num,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  refine (Real.rpow_le_rpow (by positivity) r (by linarith)).trans ?_
  have e : 0 < ((u^12:ℕ):ℝ) := by positivity
  rw [Real.mul_rpow (by norm_num) e.le,Real.rpow_add e,
    Interval.price_eq (i:=18) u (by norm_num),mul_comm ((u^18:ℕ):ℝ),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right f (by positivity))
    (Nat.cast_le.mpr (Nat.pow_le_pow_right q (by decide))) (by positivity) (by positivity)

/-! Pay a composed wide-rank movement at the common scan rate. -/
section
open Timeline.Track
variable (y : Trip F) (e : Guard.Kit F δ)

theorem Trip.cost_wide (l : e.E ≤ i) (w : y.N ≤ M) :
    Wide.price δ e.E y.K y.large ≤
      64*5^e.E*price δ y.u M i (y.u^20) := by
  have g : (y.large:ℝ) ≤ 4*y.N := by unfold Trip.large; simp
  have a := rank_factor e.pos e.small y.positive y.rank_cap
  have b : (logFactor y.large:ℝ)^e.E ≤ (5*(logFactor y.N:ℝ))^e.E :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (logFactor_scale (k:=4) (n:=y.N) le_rfl)) _
  have f := mul_le_mul (mul_le_mul g a (by positivity) (by positivity))
    b (by positivity) (by positivity)
  have v : ((y.N:ℝ)*(logFactor y.N:ℝ)^e.E) ≤
      (y.N:ℝ)*(logFactor y.N:ℝ)^2 * (logFactor y.N:ℝ)^e.E :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))) (by positivity)
  refine f.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (price_mono (u:=y.u) e.pos w l le_rfl) (by positivity))
  unfold price rate Interval.rate Route.multiplier
  rw [mul_pow]
  have r := mul_le_mul_of_nonneg_left v
    (by positivity : 0 ≤ 64*(5:ℝ)^e.E*((y.u^20:ℕ):ℝ)*((y.u^12:ℕ):ℝ)^δ)
  linarith only [r]

end

/-! The special movement, the initial scan and the new tie are all paid in the same call. -/
section
variable (y : Trip F) (e : Guard.Kit F δ)

theorem Trip.cap_le (p : 0 < δ) (l : 1 ≤ i) (w : y.N ≤ M) :
    y.cap δ ≤ 2*price δ y.u M i (y.u^15) :=
  guard_bill p w l ((by decide : 0 < 165).trans_le y.room)
    y.positive (pow_pos y.positive _)

theorem Trip.peak_le (l : e.E+1 ≤ i) (w : y.N ≤ M) :
    y.peak e ≤ (8+64*5^e.E)*price δ y.u M i (y.u^20) := by
  have h := y.cost_wide e (le_trans (Nat.le_succ _) l) w
  have j : price δ y.u M i (y.u^15) ≤ price δ y.u M i (y.u^20) :=
    price_le (Nat.pow_le_pow_right y.positive (by decide))
  have a := (y.cap_le e.pos (by omega) w).trans
    (mul_le_mul_of_nonneg_left j (by norm_num))
  have g := (y.floor_bill e.pos).trans ((guard_basic e.pos w).trans j)
  have z : y.fastBill e ≤ 2*price δ y.u M i (y.u^20) :=
    guard_bill e.pos w l ((by decide : 0 < 165).trans_le y.room)
      y.positive (pow_pos y.positive _)
  have b := add_le_add (add_le_add a (add_le_add
    (y.work.trans (mul_le_mul_of_nonneg_left g (by norm_num))) h)) z
  exact b.trans_eq (by ring)

end

/-! Common costs split into the period charge, one directory, and the certified search amount. -/
section
open Period.Stock
variable (y : Trip F) (e : Guard.Kit F δ)

def Trip.credit (m : ℕ) := 192384*y.periods*y.u^12 + 3*y.u^15 + m

theorem Trip.common_price (q : y.side) (l : e.E+1 ≤ i) (j : 2 ≤ i)
    (w : y.N ≤ M) (h : y.distance ≤ 15000*y.x.1.rows*logFactor y.x.1.rows) :
    y.ordinaryTime e q ≤ price δ y.u M i (y.credit (y.use e q)) := by
  have a := y.cap_le e.pos (i:=i) (by omega) w
  have b := (y.fuel_real e.pos).trans (guard_basic (i:=i) e.pos w)
  have t := y.basic_le e.pos h
  rw [price_power] at t
  have r := t.trans (mul_le_mul_of_nonneg_left
    (price_mono (u:=y.u) e.pos w j le_rfl) (by positivity))
  have f := guard_rate (u:=y.u) (m:=y.use e q) e.pos w l
  refine (add_le_add (add_le_add a r) (add_le_add b f)).trans_eq ?_
  unfold price Trip.credit
  push_cast
  ring

end

end

end NR53.Branched.Rescan.Outer
