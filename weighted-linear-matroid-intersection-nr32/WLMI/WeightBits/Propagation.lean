import Std

/-!
# Rational heights along adaptive affine traces

A trace retains all values, including values later discarded when an alarm fires.
An affine step can read any two previously produced values. Its bounded
integer coefficients, positive denominator and operand choices may depend on
the run. The trace model is independent of WLMI's correctness invariants.

We track one positive denominator for the whole history. This avoids adding
denominator exponents when two expressions share a large subcomputation.
-/

namespace WLMI.WeightBits

/-- Reduced numerator and denominator each fit in b+1 magnitude bits. -/
def Height (x : Rat) (b : Nat) : Prop :=
  x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

/-- An integer of bounded magnitude represents x after multiplication by d.
Positivity of d is an obligation when converting to reduced heights. -/
def AtDen (d b : Nat) (x : Rat) : Prop :=
  ∃ a : Int, a.natAbs ≤ 2^b ∧ x * (d : Rat) = (a : Rat)

variable {d e b c k t : Nat} {x y z : Rat}

private theorem ratPos (h : 0 < d) : (d : Rat) ≠ 0 := by
  have := Rat.natCast_pos.mpr h
  exact Rat.ne_of_gt this

theorem AtDen.height (hx : AtDen d b x) (hd : 0 < d) (hb : d ≤ 2^b) :
    Height x b := by
  obtain ⟨a,ha,h⟩ := hx
  have eq : mkRat a d = x := by
    rw [Rat.mkRat_eq_div, ← h, Rat.mul_div_cancel (ratPos hd)]
  obtain ⟨m,hm,he,hf⟩ := Rat.mkRat_num_den (n':=x.num) (d':=x.den)
    (z':=x.den_nz) (c:=x.reduced) (Nat.ne_of_gt hd) eq
  rw [he, Int.natAbs_mul] at ha
  rw [hf] at hb
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)) ha,
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)) hb⟩

theorem Height.atDen (hx : Height x b) : AtDen x.den b x := by
  refine ⟨x.num, hx.1, ?_⟩
  have h : (x.num : Rat) / (x.den : Rat) = x :=
    (Rat.mkRat_eq_div ..).symm.trans (Rat.mkRat_self x)
  exact (congrArg (· * (x.den : Rat)) h.symm).trans
    (Rat.div_mul_cancel (ratPos (Nat.pos_of_ne_zero x.den_nz)))

theorem Height.mono (hx : Height x b) (h : b ≤ c) : Height x c :=
  ⟨Nat.le_trans hx.1 (Nat.pow_le_pow_right (by decide) h),
   Nat.le_trans hx.2 (Nat.pow_le_pow_right (by decide) h)⟩

theorem AtDen.mono (hx : AtDen d b x) (h : b ≤ c) : AtDen d c x := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a,Nat.le_trans ha (Nat.pow_le_pow_right (by decide) h),he⟩

theorem AtDen.zero (d b : Nat) : AtDen d b 0 :=
  ⟨0,Nat.zero_le _,Rat.zero_mul _⟩

theorem AtDen.one (hd : d ≤ 2^b) : AtDen d b 1 :=
  ⟨d,hd,by rw [Rat.intCast_natCast, Rat.one_mul]⟩

theorem AtDen.int (a : Int) (ha : a.natAbs ≤ 2^b) : AtDen 1 b (a : Rat) :=
  ⟨a,ha,Rat.mul_one _⟩

theorem AtDen.neg (hx : AtDen d b x) : AtDen d b (-x) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨-a,by rw [Int.natAbs_neg]; exact ha,by rw [Rat.neg_mul, he, Rat.intCast_neg]⟩

theorem AtDen.add (hx : AtDen d b x) (hy : AtDen d b y) : AtDen d (b+1) (x+y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨u,hu,hf⟩ := hy
  refine ⟨a+u,Nat.le_trans (Int.natAbs_add_le ..) ?_,?_⟩
  · rw [Nat.pow_succ]; omega
  · rw [Rat.add_mul, he, hf, Rat.intCast_add]

theorem AtDen.sub (hx : AtDen d b x) (hy : AtDen d b y) : AtDen d (b+1) (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hy.neg

theorem AtDen.mul (hx : AtDen d b x) (hy : AtDen e c y) :
    AtDen (d*e) (b+c) (x*y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨u,hu,hf⟩ := hy
  refine ⟨a*u,?_,?_⟩
  · rw [Int.natAbs_mul, Nat.pow_add]
    exact Nat.mul_le_mul ha hu
  · rw [Rat.natCast_mul, Rat.intCast_mul, ← he, ← hf]
    rw [Rat.mul_assoc x y, ← Rat.mul_assoc y, Rat.mul_comm y (d : Rat),
      Rat.mul_assoc (d : Rat), Rat.mul_assoc x]

theorem AtDen.scale (hx : AtDen d b x) (h : e ≤ 2^c) : AtDen (d*e) (b+c) x := by
  have he := hx.mul (one h)
  rw [Rat.mul_one] at he
  exact he

theorem AtDen.mulInt (hx : AtDen d b x) {a : Int} (h : a.natAbs ≤ 2^c) :
    AtDen d (b+c) (x * (a : Rat)) := by
  have he := hx.mul (int a h)
  rw [Nat.mul_one] at he
  exact he

theorem AtDen.pow (hx : AtDen d b x) (n : Nat) : AtDen (d^n) (b*n) (x^n) := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.mul_zero,Rat.pow_zero]; exact one (by decide)
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Rat.pow_succ]
    exact ih.mul hx

theorem Height.mul (hx : Height x b) (hy : Height y c) : Height (x*y) (b+c) := by
  apply (hx.atDen.mul hy.atDen).height
  · exact Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
  · rw [Nat.pow_add]; exact Nat.mul_le_mul hx.2 hy.2

theorem Height.pow (hx : Height x b) (n : Nat) : Height (x^n) (b*n) := by
  apply (hx.atDen.pow n).height (Nat.pow_pos (Nat.pos_of_ne_zero x.den_nz))
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hx.2 _

theorem Height.inv (hx : Height x b) : Height x⁻¹ b := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul]
    have h : x.num.sign.natAbs ≤ 1 := by
      cases x.num with
      | ofNat n => cases n <;> exact Nat.le_of_ble_eq_true rfl
      | negSucc n => exact Nat.le_refl _
    exact Nat.le_trans (Nat.mul_le_mul h (show (x.den : Int).natAbs ≤ 2^b from hx.2))
      (by rw [Nat.one_mul]; exact Nat.le_refl _)
  · rw [Rat.den_inv]; split
    · exact Nat.two_pow_pos b
    · exact hx.1

theorem Height.div (hx : Height x b) (hy : Height y c) : Height (x/y) (b+c) :=
  hx.mul hy.inv

end WLMI.WeightBits
