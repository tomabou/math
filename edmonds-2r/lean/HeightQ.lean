import Height
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-! # Rational entry sizes

The height is the least nonnegative exponent bounding the absolute numerator
and the positive denominator by the same power of two. The determinant bound
uses one common denominator per column, followed by the integer Leibniz
formula. In particular it does not assume that elimination is fraction-free.
-/

set_option autoImplicit false
namespace SymbolicRank

/-- The ceiling of the base-two logarithm of the larger part of a reduced fraction. -/
def ratBits (q : ℚ) : ℕ := Nat.clog 2 (max q.num.natAbs q.den)

theorem ratBits_le {q : ℚ} {B : ℕ} :
    ratBits q ≤ B ↔ q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B := by
  rw [ratBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2), max_le_iff]

namespace ratBits

theorem parts (q : ℚ) :
    q.num.natAbs ≤ 2^ratBits q ∧ q.den ≤ 2^ratBits q :=
  ratBits_le.mp le_rfl

/-- Passing from an integral fraction to its reduced form cannot increase
the size of either part. -/
theorem of_fraction {q : ℚ} {a d : ℤ} {B : ℕ} (hd : d ≠ 0)
    (eq : q = Rat.divInt a d) (ha : a.natAbs ≤ 2^B) (hb : d.natAbs ≤ 2^B) :
    ratBits q ≤ B := by
  obtain ⟨c, hn, he⟩ := Rat.num_den_mk hd eq
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul (he ▸ hd))
  rw [hn, Int.natAbs_mul] at ha
  rw [he, Int.natAbs_mul, Int.natAbs_natCast] at hb
  exact ratBits_le.mpr ⟨(Nat.le_mul_of_pos_left _ hc).trans ha,
    (Nat.le_mul_of_pos_left _ hc).trans hb⟩

theorem zero : ratBits 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [ratBits_le]
  simp

theorem one : ratBits 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [ratBits_le]
  simp

theorem neg (a : ℚ) : ratBits (-a) = ratBits a := by
  simp [ratBits]

theorem inv_le (a : ℚ) : ratBits a⁻¹ ≤ ratBits a := by
  by_cases h : a = 0
  · simp [h]
  exact of_fraction (Rat.num_ne_zero.mpr h) (Rat.inv_def a)
    (by rw [Int.natAbs_natCast]; exact (parts a).2) (parts a).1

theorem inv (a : ℚ) : ratBits a⁻¹ = ratBits a :=
  le_antisymm (inv_le a) (by simpa only [inv_inv] using inv_le a⁻¹)

theorem add (a b : ℚ) : ratBits (a + b) ≤ ratBits a + ratBits b + 1 := by
  have ha := parts a
  have hb := parts b
  have hd := Int.natCast_ne_zero.mpr (Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero)
  refine of_fraction hd ((Rat.add_def' a b).trans (Rat.mkRat_eq_divInt _ _)) ?_ ?_
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, pow_add, mul_two, Nat.mul_comm b.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul ha.2 hb.1)
  · rw [Int.natAbs_natCast, pow_succ, pow_add, mul_two]
    exact (Nat.mul_le_mul ha.2 hb.2).trans (Nat.le_add_right _ _)

theorem sub (a b : ℚ) : ratBits (a - b) ≤ ratBits a + ratBits b + 1 := by
  simpa only [sub_eq_add_neg, neg] using add a (-b)

theorem mul (a b : ℚ) : ratBits (a * b) ≤ ratBits a + ratBits b := by
  have hd := Int.natCast_ne_zero.mpr (Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero)
  refine of_fraction hd ((Rat.mul_def' a b).trans (Rat.mkRat_eq_divInt _ _)) ?_ ?_
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (parts a).1 (parts b).1
  · rw [Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul (parts a).2 (parts b).2

theorem div (a b : ℚ) : ratBits (a / b) ≤ ratBits a + ratBits b := by
  simpa only [div_eq_mul_inv, inv] using mul a b⁻¹

theorem natCast (n : ℕ) : ratBits (n : ℚ) ≤ n := by
  rw [ratBits_le, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  exact ⟨(Nat.lt_pow_self (by decide : 1 < 2)).le, Nat.one_le_pow _ _ (by decide)⟩

open Finset

private theorem sum_bound {I : Type*} (s : Finset I) (f : I → ℤ) (L : ℕ)
    (h : ∀ i, (f i).natAbs ≤ L) : (∑ i ∈ s, f i).natAbs ≤ s.card * L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i) ih)

private theorem prod_bound {I : Type*} (s : Finset I) (f : I → ℤ) (L : ℕ)
    (h : ∀ i, (f i).natAbs ≤ L) : (∏ i ∈ s, f i).natAbs ≤ L ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Int.natAbs_mul, pow_succ, Nat.mul_comm (L ^ _)]
    exact Nat.mul_le_mul (h i) ih

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The permutation expansion has exactly `n!` summands of at most `L^n` in absolute value. -/
theorem int_det_bound (C : Matrix J J ℤ) (L : ℕ)
    (h : ∀ i j, (C i j).natAbs ≤ L) :
    C.det.natAbs ≤ (Fintype.card J).factorial * L ^ Fintype.card J := by
  rw [Matrix.det_apply, ← Fintype.card_perm, ← card_univ]
  apply sum_bound
  intro σ
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul,
    Int.units_natAbs, one_mul, ← card_univ]
  exact prod_bound univ _ _ (fun j => h (σ j) j)

/-- Clear all denominators separately in each column. Each integer entry and
each column multiplier is a product of exactly `n` factors bounded by `2^B`. -/
theorem clear_columns (A : Matrix J J ℚ) (B : ℕ) (h : ∀ i j, ratBits (A i j) ≤ B) :
    ∃ (C : Matrix J J ℤ) (D : ℕ), D ≠ 0 ∧
      A.det = Rat.divInt C.det (D : ℤ) ∧
      (∀ i j, (C i j).natAbs ≤ (2^B)^Fintype.card J) ∧
      D ≤ ((2^B)^Fintype.card J)^Fintype.card J := by
  let d (j : J) := ∏ k, (A k j).den
  let e (i j : J) := ∏ k ∈ univ.erase i, (A k j).den
  let C : Matrix J J ℤ := Matrix.of (fun i j => (A i j).num * (e i j : ℤ))
  have split (i j : J) : d j = (A i j).den * e i j :=
    (mul_prod_erase univ (fun k => (A k j).den) (mem_univ i)).symm
  have hden (i j : J) := (ratBits_le.mp (h i j)).2
  have hd : (∏ j, d j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    prod_ne_zero_iff.mpr fun k _ => (A k j).den_ne_zero
  refine ⟨C, ∏ j, d j, hd, ?_, ?_, ?_⟩
  · have eq : (Int.castRingHom ℚ).mapMatrix C =
        Matrix.of (fun i j => (d j : ℚ) * A i j) := by
      ext i j
      change (((A i j).num * (e i j : ℤ) : ℤ) : ℚ) = (d j : ℚ) * A i j
      rw [Int.cast_mul, Int.cast_natCast, split, Nat.cast_mul,
        mul_right_comm, Rat.den_mul_eq_num]
    have cast := (Int.castRingHom ℚ).map_det C
    rw [eq, Matrix.det_mul_row, ← Nat.cast_prod] at cast
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.mpr hd), mul_comm]
    exact cast.symm
  · intro i j
    change ((A i j).num * (e i j : ℤ)).natAbs ≤ _
    have he : e i j ≤ (2^B)^(univ.erase i).card :=
      prod_le_pow_card _ _ _ (fun k _ => hden k j)
    rw [Int.natAbs_mul, Int.natAbs_natCast, ← card_univ, ← card_erase_add_one (mem_univ i),
      pow_succ, Nat.mul_comm ((2^B)^_)]
    exact Nat.mul_le_mul (ratBits_le.mp (h i j)).1 he
  · rw [← card_univ]
    exact prod_le_pow_card univ d _ (fun j _ =>
      prod_le_pow_card univ _ _ (fun k _ => hden k j))

/-- The determinant requires only quadratically many copies of the entry
bound, even when every entry has a different denominator. -/
theorem det (A : Matrix J J ℚ) (B : ℕ) (h : ∀ i j, ratBits (A i j) ≤ B) :
    ratBits A.det ≤ (Fintype.card J)^2 * (B + 1) := by
  obtain ⟨C,D,hd,eq,hc,hd'⟩ := clear_columns A B h
  let n := Fintype.card J
  have hn : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left
      (Nat.lt_pow_self (by decide : 1 < 2)).le n)
  have hpow : (2^n)^n * ((2^B)^n)^n = 2^(n^2 * (B + 1)) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  refine of_fraction (Int.natCast_ne_zero.mpr hd) eq ?_ ?_
  · exact (int_det_bound C _ hc).trans ((Nat.mul_le_mul_right _ hn).trans_eq hpow)
  · rw [Int.natAbs_natCast]
    have pos : 0 < (2^n)^n := Nat.pow_pos (Nat.pow_pos (by decide))
    exact hd'.trans ((Nat.le_mul_of_pos_left _ pos).trans_eq hpow)

end ratBits

/-- Rational arithmetic uses the binary height of a reduced fraction. -/
instance ratHeight : Height ℚ where
  ht := ratBits
  zero := by rw [ratBits.zero]; exact Nat.zero_le _
  one := by rw [ratBits.one]; exact Nat.zero_le _
  neg a := (ratBits.neg a).le
  inv a := (ratBits.inv_le a).trans (Nat.le_succ _)
  add := ratBits.add
  sub := ratBits.sub
  mul a b := (ratBits.mul a b).trans (Nat.le_succ _)
  div a b := (ratBits.div a b).trans (Nat.le_succ _)
  det {J} _ _ A B h := by
    let n := Fintype.card J
    apply (ratBits.det A B h).trans
    apply Nat.mul_le_mul_right
    calc
      n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      _ ≤ 8 * (n+1)^4 := Nat.le_mul_of_pos_left _ (by decide)

theorem nat_ht (n : ℕ) : ht (n : ℚ) ≤ n + 1 :=
  (ratBits.natCast n).trans (Nat.le_succ _)

theorem rat_parts (q : ℚ) : q.num.natAbs ≤ 2^(ht q) ∧ q.den ≤ 2^(ht q) :=
  ratBits.parts q

theorem rat_ht_le_iff {q : ℚ} {B : ℕ} :
    ht q ≤ B ↔ q.num.natAbs ≤ 2^B ∧ q.den ≤ 2^B :=
  ratBits_le

/-- Binary digits of the numerator magnitude and denominator, plus a sign bit.
Zero is written using one binary digit. -/
def ratBinarySize (q : ℚ) : ℕ := Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 3

/-- The abstract height and the ordinary binary size are linearly related. -/
theorem rat_binary_size (q : ℚ) :
    ht q ≤ ratBinarySize q ∧ ratBinarySize q ≤ 2 * ht q + 3 := by
  have hb : 1 < (2 : ℕ) := by decide
  unfold ratBinarySize
  constructor
  · apply rat_ht_le_iff.mpr
    constructor
    · exact (Nat.lt_pow_succ_log_self hb q.num.natAbs).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Nat.lt_pow_succ_log_self hb q.den).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
  · have a := Nat.log_mono_right (b := 2) (rat_parts q).1
    have d := Nat.log_mono_right (b := 2) (rat_parts q).2
    rw [Nat.log_pow hb] at a d
    omega

end SymbolicRank
