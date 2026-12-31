import Rank2.PivotLocal.Supplies

/-! Common integer radius for the three passes. Bounds at the endpoints include all rounding errors. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j : ℕ}

namespace Scale

def root (m : ℕ) := (width m:ℝ)^(1/400:ℝ)
def radius (Q m : ℕ) := Q + 2*⌈root m⌉₊

theorem big (Q m : ℕ) : Q ≤ radius Q m := Nat.le_add_right ..

theorem pos (m : ℕ) : 1 ≤ (width m:ℝ) := by
  exact_mod_cast (Nat.le_add_right 1 m)

theorem roundUp (m : ℕ) : width m ≤ ⌈root m⌉₊ ^ 400 := by
  have h := pow_le_pow_left₀ (show 0 ≤ root m by unfold root; positivity) (Nat.le_ceil _) 400
  rw [root,← Real.rpow_mul_natCast (by positivity),
    show (1/400:ℝ) * (↑(400:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

theorem length (Q m : ℕ) : 4 * width m ≤ radius Q m ^ 400 := by
  calc
    _ ≤ 2^400 * ⌈root m⌉₊ ^ 400 := Nat.mul_le_mul (by decide) (roundUp m)
    _ = (2*⌈root m⌉₊)^400 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left ..) _

theorem unit (Q m : ℕ) : 1 ≤ radius Q m := by
  have hl : 1 ≤ root m := Real.one_le_rpow (pos m) (by norm_num)
  have hc : 1 ≤ ⌈root m⌉₊ := by exact_mod_cast hl.trans (Nat.le_ceil _)
  unfold radius
  omega

theorem integer (Q m : ℕ) : radius Q m ≤ Q + 2 * width m := by
  have h : root m ≤ (width m:ℝ)^((1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (pos m) (by norm_num)
  rw [Real.rpow_one] at h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.ceil_le.mpr h)) _

theorem ratio (Q m : ℕ) :
    (radius Q m:ℝ) ≤ ((Q+4:ℕ):ℝ) * root m := by
  have hl : 1 ≤ root m := Real.one_le_rpow (pos m) (by norm_num)
  have hc := (Nat.ceil_lt_add_one (le_trans zero_le_one hl)).le
  have hq := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) Q)
  unfold radius
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith

theorem power (Q m k : ℕ) :
    ((radius Q m ^ k:ℕ):ℝ) ≤ (((Q+4)^k:ℕ):ℝ) * (width m:ℝ)^((1/400:ℝ)*k) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.rpow_mul_natCast (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (ratio Q m) _

theorem bound (Q m : ℕ) : radius Q m ^ 400 ≤ (Q+4)^400 * width m := by
  have h := power Q m 400
  rw [show (1/400:ℝ)*(↑(400:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

theorem input (Q m B : ℕ) :
    Stage.slack (199/200) B m ≤ B * radius Q m ^ 398 := by
  refine Nat.mul_le_mul_left _ (Nat.ceil_le.mpr ?_)
  rw [show (199/200:ℝ) = (1/400:ℝ)*↑(398:ℕ) by norm_num,
    Real.rpow_mul_natCast (by positivity),Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈root m⌉₊ ≤ radius Q m by unfold radius; omega))

theorem target (Q m : ℕ) :
    100*radius Q m^288 ≤ Stage.slack (18/25) (100*(Q+4)^288) m := by
  have h := power Q m 288
  rw [show (1/400:ℝ)*(↑(288:ℕ):ℝ) = 18/25 by norm_num] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  rw [← Nat.cast_mul] at h'
  unfold Stage.slack
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.cast_le.mp h')

theorem growth (Q m : ℕ) (hε : 0 < ε) :
    (radius Q m:ℝ)^(1198+450*(ε/2)) ≤
      ((Q+4:ℕ):ℝ)^(1198+450*(ε/2)) * (width m:ℝ)^(599/200+ε) := by
  have h := Real.rpow_le_rpow (by positivity) (ratio Q m)
    (show 0 ≤ 1198+450*(ε/2) by positivity)
  rw [Real.mul_rpow (by positivity) (show 0 ≤ root m by unfold root; positivity),
    root,← Real.rpow_mul (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (pos m)
    (by linarith)) (by positivity))

end Scale
end Rank2.PivotLocal
