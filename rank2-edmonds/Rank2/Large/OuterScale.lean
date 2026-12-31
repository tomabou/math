import Rank2.Large.OuterHeight

/-! The same choice of integer scale accounts for both target exponents.
The quadratically sized alphabet dominates all uses of the fine scale. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch.Scale

def root (m : ℕ) := (width m:ℝ)^(1/3200:ℝ)
def size (Q m : ℕ) := Q + ⌈root m⌉₊

theorem big (Q m : ℕ) : Q ≤ size Q m := Nat.le_add_right ..

theorem pos (m : ℕ) : 1 ≤ (width m:ℝ) := by
  exact_mod_cast (Nat.le_add_right 1 m)

theorem length (Q m : ℕ) : width m ≤ size Q m ^ 3200 := by
  have hp : root m ≤ (size Q m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have h := pow_le_pow_left₀ (show 0 ≤ root m by unfold root; positivity) hp 3200
  rw [root,← Real.rpow_mul_natCast (by positivity),
    show (1/3200:ℝ) * (↑(3200:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

theorem integer (Q m : ℕ) : size Q m ≤ Q + width m := by
  have h : root m ≤ (width m:ℝ)^((1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (pos m) (by norm_num)
  rw [Real.rpow_one] at h
  exact Nat.add_le_add_left (Nat.ceil_le.mpr h) _

theorem ratio (Q m : ℕ) :
    (size Q m:ℝ) ≤ ((Q+2:ℕ):ℝ) * root m := by
  have hl : 1 ≤ root m := Real.one_le_rpow (pos m) (by norm_num)
  have hc := (Nat.ceil_lt_add_one (le_trans zero_le_one hl)).le
  have hq := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) Q)
  unfold size
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem size_power (Q m k : ℕ) :
    ((size Q m ^ k:ℕ):ℝ) ≤ (((Q+2)^k:ℕ):ℝ) * (width m:ℝ)^((1/3200:ℝ)*k) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.rpow_mul_natCast (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (ratio Q m) _

theorem target (Q m : ℕ) :
    534*size Q m^3184 ≤ Stage.slack (199/200) (534*(Q+2)^3184) m := by
  have h := size_power Q m 3184
  rw [show (1/3200:ℝ)*(↑(3184:ℕ):ℝ) = 199/200 by norm_num] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  rw [← Nat.cast_mul] at h'
  unfold Stage.slack
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.cast_le.mp h')

theorem square (Q m : ℕ) :
    size Q m ^ 33 ≤ (Q+2)^33 * (width m)^2 := by
  have h := size_power Q m 33
  have hl : (width m:ℝ)^((1/3200:ℝ)*↑(33:ℕ)) ≤ (width m:ℝ)^(2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (pos m) (by norm_num)
  rw [Real.rpow_two] at hl
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem grid (Q l m : ℕ) :
    l*((width m)^2 + size Q m ^ 33) ≤ l*(1+(Q+2)^33) * (width m)^2 := by
  rw [Nat.mul_assoc,Nat.add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (square Q m) _)

def constant (Q : ℕ) : ℝ := 54264310 * (((Q+2)^9584:ℕ):ℝ)

theorem positive (Q : ℕ) : 0 < constant Q := by unfold constant; positivity

theorem time (Q m : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ((54264310*size Q m^9584:ℕ):ℝ) ≤ constant Q * (width m:ℝ)^(599/200+ε) := by
  have h := size_power Q m 9584
  rw [show (1/3200:ℝ)*(↑(9584:ℕ):ℝ) = 599/200 by norm_num] at h
  have hh := Real.rpow_le_rpow_of_exponent_le (pos m) (le_add_of_nonneg_right
    (a := (599/200:ℝ)) he)
  unfold constant
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hh
    (by positivity))) (by positivity)

end Rank2.Large.Batch.Scale
