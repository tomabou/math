import HeightQ

/-! # Bit sizes of rational arithmetic

We bound integer temporaries using the heights of reduced inputs. Each
gate uses the reduced fractions of its two inputs, forms cross-products,
and normalizes the resulting numerator and denominator. The bounds
include quotient, product and remainder at each Euclidean division.
-/

set_option autoImplicit false
namespace SymbolicRank
namespace RatTrace

/-- States of the Euclidean algorithm starting from `(d,n)`. -/
inductive Euclid (d n : ℕ) : ℕ → ℕ → Prop where
  | start : Euclid d n d n
  | step {a b : ℕ} : Euclid d n a b → a ≠ 0 → Euclid d n (b % a) a

namespace Euclid
variable {d n a b M : ℕ}

/-- The terminal state contains the gcd used to reduce the fraction. -/
theorem finish (h : Euclid d n a b) : Euclid d n 0 (a.gcd b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases z : a = 0
    · subst a
      rwa [Nat.gcd_zero_left]
    · rw [Nat.gcd_rec]
      exact ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero z)) (h.step z)

/-- Both operands, the quotient, its product with the divisor, and the
remainder stay within the original integer bound. -/
theorem small (h : Euclid d n a b) (hd : d ≤ M) (hn : n ≤ M) :
    a ≤ M ∧ b ≤ M ∧ b / a ≤ M ∧ b / a * a ≤ M ∧ b % a ≤ M := by
  have pair : a ≤ M ∧ b ≤ M := by
    induction h with
    | start => exact ⟨hd,hn⟩
    | step _ _ ih => exact ⟨(Nat.mod_le _ _).trans ih.2,ih.1⟩
  exact ⟨pair.1, pair.2, (Nat.div_le_self _ _).trans pair.2,
    (Nat.div_mul_le_self _ _).trans pair.2, (Nat.mod_le _ _).trans pair.2⟩

end Euclid

/-- Temporaries for normalization of `n / d`, measured in absolute value. -/
structure Reduction (n d : ℤ) (M : ℕ) : Prop where
  signed : (d.sign * n).natAbs ≤ M
  gcd : d.gcd n ≤ M
  steps : ∀ a b, Euclid d.natAbs n.natAbs a b →
    a ≤ M ∧ b ≤ M ∧ b / a ≤ M ∧ b / a * a ≤ M ∧ b % a ≤ M

theorem reduction {n d : ℤ} {M : ℕ} (hn : n.natAbs ≤ M) (hd : d.natAbs ≤ M) :
    Reduction n d M := by
  refine ⟨?_,?_,fun _ _ s => s.small hd hn⟩
  · rw [Int.natAbs_mul,Int.natAbs_sign]
    split <;> simp [hn]
  · have last := (Euclid.start (d := d.natAbs) (n := n.natAbs)).finish
    rw [Int.gcd_def]
    exact (last.small hd hn).2.1

theorem binary {x : ℚ} {D : ℕ} (h : ht x ≤ D) :
    ratBinarySize x ≤ 2 * D + 3 :=
  (rat_binary_size x).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 3)

end RatTrace

namespace Gate

/-- Numerator before normalization. -/
def rawNum (op : Gate) (x y : ℚ) : ℤ :=
  match op with
  | .add => x.num * y.den + y.num * x.den
  | .sub => x.num * y.den - y.num * x.den
  | .mul => x.num * y.num
  | .div => x.num * y.den

/-- A division can produce a negative denominator before normalization. -/
def rawDen (op : Gate) (x y : ℚ) : ℤ :=
  match op with
  | .div => (x.den : ℤ) * y.num
  | _ => (x.den : ℤ) * y.den

theorem raw_eval (op : Gate) (x y : ℚ) :
    op.eval x y = Rat.divInt (op.rawNum x y) (op.rawDen x y) := by
  cases op with
  | add => rw [eval, Rat.add_def', Rat.mkRat_eq_divInt, Int.natCast_mul]; rfl
  | sub => rw [eval, Rat.sub_def', Rat.mkRat_eq_divInt, Int.natCast_mul]; rfl
  | mul => rw [eval, Rat.mul_def', Rat.mkRat_eq_divInt, Int.natCast_mul]; rfl
  | div => exact Rat.div_def' x y

theorem raw_den_ne_zero (op : Gate) (x y : ℚ) (safe : op = .div → y ≠ 0) :
    op.rawDen x y ≠ 0 := by
  have a := Int.natCast_ne_zero.mpr x.den_ne_zero
  have b := Int.natCast_ne_zero.mpr y.den_ne_zero
  cases op with
  | add | sub | mul => exact mul_ne_zero a b
  | div => exact mul_ne_zero a (Rat.num_ne_zero.mpr (safe rfl))

/-- The signed numerator and gcd in the bounds are exactly the inputs to
the final exact divisions. For a safe gate this gcd is positive. -/
theorem reduced (op : Gate) (x y : ℚ) (safe : op = .div → y ≠ 0) :
    let n := op.rawNum x y
    let d := op.rawDen x y
    0 < d.gcd n ∧ (op.eval x y).num = d.sign * n / (d.gcd n : ℤ) ∧
      (op.eval x y).den = d.natAbs / d.gcd n := by
  have nz := op.raw_den_ne_zero x y safe
  dsimp only
  rw [raw_eval, Rat.num_divInt, Rat.den_divInt, if_neg nz]
  exact ⟨Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr nz),rfl,rfl⟩

/-- The four possible products, the actual unreduced numerator and denominator,
and the normalization temporaries. Only addition and subtraction can require
an extra bit beyond the product bound. -/
structure TempBound (op : Gate) (x y : ℚ) (D : ℕ) : Prop where
  numNum : (x.num * y.num).natAbs ≤ 2^(2*D)
  numDen : (x.num * (y.den : ℤ)).natAbs ≤ 2^(2*D)
  denNum : ((x.den : ℤ) * y.num).natAbs ≤ 2^(2*D)
  denDen : ((x.den : ℤ) * (y.den : ℤ)).natAbs ≤ 2^(2*D)
  numerator : (op.rawNum x y).natAbs ≤ 2^(2*D+1)
  denominator : (op.rawDen x y).natAbs ≤ 2^(2*D)
  normalize : RatTrace.Reduction (op.rawNum x y) (op.rawDen x y) (2^(2*D+1))

theorem temp_bound (op : Gate) {x y : ℚ} {D : ℕ} (hx : ht x ≤ D) (hy : ht y ≤ D) :
    op.TempBound x y D := by
  obtain ⟨xn,xd⟩ := rat_ht_le_iff.mp hx
  obtain ⟨yn,yd⟩ := rat_ht_le_iff.mp hy
  have mul {a b : ℤ} (ha : a.natAbs ≤ 2^D) (hb : b.natAbs ≤ 2^D) :
      (a*b).natAbs ≤ 2^(2*D) := by
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul ha hb
  have dx : (x.den : ℤ).natAbs ≤ 2^D := by rw [Int.natAbs_natCast]; exact xd
  have dy : (y.den : ℤ).natAbs ≤ 2^D := by rw [Int.natAbs_natCast]; exact yd
  have nn := mul xn yn
  have nd := mul xn dy
  have dn := mul dx yn
  have dd := mul dx dy
  have sum := Nat.add_le_add nd (mul yn dx)
  have num : (op.rawNum x y).natAbs ≤ 2^(2*D+1) := by
    rw [pow_succ, mul_two]
    cases op with
    | add => exact (Int.natAbs_add_le _ _).trans sum
    | sub => exact (Int.natAbs_sub_le _ _).trans sum
    | mul => exact nn.trans (Nat.le_add_right _ _)
    | div => exact nd.trans (Nat.le_add_right _ _)
  have den : (op.rawDen x y).natAbs ≤ 2^(2*D) := by
    cases op with
    | add | sub | mul => exact dd
    | div => exact dn
  exact ⟨nn,nd,dn,dd,num,den,RatTrace.reduction num
    (den.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))⟩

end Gate

end SymbolicRank
