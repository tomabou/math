import SCInstances
import ModelMachine

/-!
# Integer sizes inside a rational arithmetic instruction

The execution instrument measures the heights of the reduced rationals.
Here we also bound the unreduced pair and the intermediate remainders
used to compute its gcd. The time model still counts a rational field
operation once.
-/

set_option autoImplicit false
namespace BoundedRank.Rational

/-- Cross-multiplication before cancellation. As for the ambient field,
division by zero is interpreted as zero. -/
def raw (x y : ℚ) : BinOp → ℤ × ℤ
  | .add => (x.num*y.den + x.den*y.num, (x.den : ℤ)*y.den)
  | .sub => (x.num*y.den - x.den*y.num, (x.den : ℤ)*y.den)
  | .mul => (x.num*y.num, (x.den : ℤ)*y.den)
  | .div => (x.num*y.den, (x.den : ℤ)*y.num)

theorem raw_value (x y : ℚ) (op : BinOp) :
    ((raw x y op).1 : ℚ) / ((raw x y op).2 : ℚ) = op.apply x y := by
  have hx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  cases op <;> simp only [raw,BinOp.apply,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  · rw [← div_add_div _ _ hx hy,Rat.num_div_den,Rat.num_div_den]
  · rw [← div_sub_div _ _ hx hy,Rat.num_div_den,Rat.num_div_den]
  · rw [← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]
  · calc
      _ = (x.num : ℚ) / x.den * ((y.num : ℚ) / y.den)⁻¹ := by rw [inv_div,div_mul_div_comm]
      _ = _ := by rw [Rat.num_div_den,Rat.num_div_den,div_eq_mul_inv]

theorem cross_product {a b : ℤ} {H : ℕ} (ha : a.natAbs ≤ 2^H) (hb : b.natAbs ≤ 2^H) :
    (a*b).natAbs ≤ 2^(H+H) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul ha hb

theorem raw_bits {x y : ℚ} {H : ℕ} (hx : ht x ≤ H) (hy : ht y ≤ H) (op : BinOp) :
    (raw x y op).1.natAbs.size ≤ 2*H+2 ∧ (raw x y op).2.natAbs.size ≤ 2*H+2 := by
  obtain ⟨xa,xb⟩ := ht_rat_le.mp hx
  obtain ⟨ya,yb⟩ := ht_rat_le.mp hy
  have xd : (x.den : ℤ).natAbs ≤ 2^H := by simpa using xb
  have yd : (y.den : ℤ).natAbs ≤ 2^H := by simpa using yb
  have ac := cross_product xa ya
  have ad := cross_product xa yd
  have bc := cross_product xd ya
  have bd := cross_product xd yd
  have small {a : ℤ} (ha : a.natAbs ≤ 2^(H+H+1)) : a.natAbs.size ≤ 2*H+2 := by
    have h := Nat.size_le_size ha
    rw [Nat.size_pow] at h
    omega
  have add {a b : ℤ} (ha : a.natAbs ≤ 2^(H+H)) (hb : b.natAbs ≤ 2^(H+H)) :
      (a+b).natAbs.size ≤ 2*H+2 := by
    apply small
    rw [pow_succ,Nat.mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)
  have solo {a : ℤ} (ha : a.natAbs ≤ 2^(H+H)) : a.natAbs.size ≤ 2*H+2 :=
    small (ha.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  cases op with
  | add => exact ⟨add ad bc,solo bd⟩
  | sub =>
    refine ⟨?_,solo bd⟩
    change (x.num*y.den - x.den*y.num).natAbs.size ≤ _
    rw [sub_eq_add_neg]
    exact add ad (by rw [Int.natAbs_neg]; exact bc)
  | mul => exact ⟨solo ac,solo bd⟩
  | div => exact ⟨solo ad,solo bc⟩

/-- One Euclidean remainder step, idle after the gcd has been found. -/
def step (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1,p.1)

private theorem step_gcd (p : ℕ × ℕ) :
    Nat.gcd (step p).1 (step p).2 = Nat.gcd p.1 p.2 := by
  rw [step]
  split
  · rfl
  · exact (Nat.gcd_rec _ _).symm

private theorem half (p : ℕ × ℕ) : 2*(step (step p)).1 ≤ p.1 := by
  rcases p with ⟨a,b⟩
  by_cases ha : a = 0
  · simp [ha,step]
  have hl := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
  by_cases hb : b % a = 0
  · simp [step,ha,hb]
  have hs := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have ht := Nat.mod_le (a-b%a) (b%a)
  rw [← Nat.mod_eq_sub_mod hl.le] at ht
  simp only [step,ha,hb,if_false]
  omega

/-- Two remainder steps remove at least one bit from the first argument. -/
theorem gcd_bound (k : ℕ) (p : ℕ × ℕ) (h : p.1.size ≤ k) :
    (step^[2*k]) p = (0,Nat.gcd p.1 p.2) := by
  induction k generalizing p with
  | zero =>
    have hz := Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rcases p with ⟨a,b⟩
    change a = 0 at hz
    simp [hz]
  | succ k ih =>
    have ht := Nat.size_le.mp h
    rw [pow_succ] at ht
    have hs := half p
    have le : (step (step p)).1.size ≤ k := Nat.size_le.mpr (by omega)
    rw [show 2*(k+1) = 2*k + 1 + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_succ_apply, ih _ le, step_gcd,step_gcd]

theorem gcd_bits {k : ℕ} {p : ℕ × ℕ} (h : p.1.size ≤ k ∧ p.2.size ≤ k) (i : ℕ) :
    ((step^[i]) p).1.size ≤ k ∧ ((step^[i]) p).2.size ≤ k := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply',step]
    split
    · exact ih
    · exact ⟨(Nat.size_le_size (Nat.mod_le _ _)).trans ih.2,ih.1⟩

/-- A binary operation with measured peak H has small reduced output and
small operands throughout cancellation of its unreduced fraction. -/
theorem binary_bits {x y : ℚ} {H : ℕ} {op : BinOp}
    (h : ((Code.binary op : Code ℚ (ℚ × ℚ) ℚ).run (x,y)).peak ≤ H) :
    let p := ((raw x y op).1.natAbs,(raw x y op).2.natAbs)
    let k := 2*H+2
    ratBits (op.apply x y) ≤ 2*H+3 ∧
    (step^[2*k]) p = (0,Nat.gcd p.1 p.2) ∧
    ∀ i : ℕ, ((step^[i]) p).1.size ≤ k ∧ ((step^[i]) p).2.size ≤ k := by
  change max (max (ht x) (ht y)) (ht (op.apply x y)) ≤ H at h
  obtain ⟨hxy,hz⟩ := max_le_iff.mp h
  obtain ⟨hx,hy⟩ := max_le_iff.mp hxy
  have r := raw_bits hx hy op
  exact ⟨ratBits_le hz,gcd_bound _ _ r.1,fun i => gcd_bits r i⟩

end BoundedRank.Rational
