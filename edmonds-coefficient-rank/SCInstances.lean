import BDAux
import SCFraction
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas

/-!
# Degree and binary-length instances for the common height

A rational is measured in lowest terms. The formula for `ratBits` counts
one sign bit and the binary digits of the two magnitudes. Zero has no
magnitude digits under `Nat.size`.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

private theorem abs_sum_bound {ι : Type} (s : Finset ι) {a : ι → ℤ} {N : ℕ}
    (h : ∀ i, (a i).natAbs ≤ N) : (∑ i ∈ s, a i).natAbs ≤ s.card*N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i) ih)

instance : Magnitude ℤ where
  fits a h := a.natAbs ≤ 2^h
  mono hx le := hx.trans (Nat.pow_le_pow_right (by decide) le)
  total a := ⟨a.natAbs,Nat.lt_two_pow_self.le⟩
  zero := by simp
  one := by simp
  neg hx := by simpa using hx
  add {x y h} hx hy := by
    rw [pow_succ, Nat.mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)
  mul {x y h k} hx hy := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hx hy
  sum {ι _ a h k} ha hc := by
    rw [pow_add, Nat.mul_comm]
    exact (abs_sum_bound Finset.univ ha).trans (Nat.mul_le_mul_right _ hc)

instance : Height ℚ := FractionSize.height ℤ ℚ

/-- An exact interpretation using the reduced numerator and denominator. -/
theorem ht_rat_le {q : ℚ} {H : ℕ} :
    ht q ≤ H ↔ q.num.natAbs ≤ 2^H ∧ q.den ≤ 2^H := by
  rw [show ht q = FractionSize.size ℤ q from rfl, FractionSize.size_le]
  constructor
  · rintro ⟨a,b,hb,ha,hb',eq⟩
    change (a : ℚ) / (b : ℚ) = q at eq
    change a.natAbs ≤ 2^H at ha
    change b.natAbs ≤ 2^H at hb'
    rw [Rat.intCast_div_eq_divInt] at eq
    obtain ⟨c,ea,eb⟩ := Rat.num_den_mk hb eq.symm
    have hc : c ≠ 0 := by
      intro h
      apply hb
      rw [eb,h,zero_mul]
    have hc' := Int.natAbs_pos.mpr hc
    rw [ea,Int.natAbs_mul] at ha
    rw [eb,Int.natAbs_mul,Int.natAbs_natCast] at hb'
    exact ⟨(Nat.le_mul_of_pos_left _ hc').trans ha,(Nat.le_mul_of_pos_left _ hc').trans hb'⟩
  · rintro ⟨ha,hb⟩
    refine ⟨q.num,q.den,Int.natCast_ne_zero.mpr q.den_nz,ha,?_,?_⟩
    · change (q.den : ℤ).natAbs ≤ 2^H
      simpa using hb
    · change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
      rw [Int.cast_natCast, Rat.num_div_den]

def ratBits (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size + 1

theorem ht_le_ratBits (q : ℚ) : ht q ≤ ratBits q := by
  apply ht_rat_le.mpr
  unfold ratBits
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem ratBits_le {q : ℚ} {H : ℕ} (h : ht q ≤ H) : ratBits q ≤ 2*H+3 := by
  obtain ⟨hn,hd⟩ := ht_rat_le.mp h
  have n := Nat.size_le_size hn
  have d := Nat.size_le_size hd
  rw [Nat.size_pow] at n d
  unfold ratBits
  omega

/-- Consecutive natural numbers give a grid in the rational case. -/
theorem ht_rat_nat (i : ℕ) : ht (i : ℚ) ≤ i := by
  rw [ht_rat_le]
  simpa using And.intro (Nat.lt_two_pow_self (n := i)).le (Nat.one_le_two_pow (n := i))

section Polynomial

variable {K : Type} [Field K]

instance : Magnitude (Polynomial K) where
  fits x h := x.natDegree ≤ h
  mono hx le := hx.trans le
  total x := ⟨x.natDegree,le_rfl⟩
  zero := by simp
  one := by simp
  neg hx := by simpa using hx
  add hx hy := (Polynomial.natDegree_add_le_of_degree_le hx hy).trans (Nat.le_succ _)
  mul hx hy := Polynomial.natDegree_mul_le_of_le hx hy
  sum {ι _ a h k} ha _ :=
    (Polynomial.natDegree_sum_le_of_forall_le Finset.univ a (fun i _ => ha i)).trans
      (Nat.le_add_right h k)

instance : Height (Aux K) := FractionSize.height (Polynomial K) (Aux K)

theorem ht_aux_le {x : Aux K} {H : ℕ} :
    ht x ≤ H ↔ ∃ a b : Polynomial K, b ≠ 0 ∧ a.natDegree ≤ H ∧ b.natDegree ≤ H ∧
      algebraMap (Polynomial K) (Aux K) a / algebraMap (Polynomial K) (Aux K) b = x :=
  FractionSize.size_le (Polynomial K)

theorem ht_poly (p : Polynomial K) :
    ht (algebraMap (Polynomial K) (Aux K) p) ≤ p.natDegree :=
  ht_aux_le.mpr ⟨p,1,one_ne_zero,le_rfl,by simp,by simp⟩

@[simp] theorem ht_constants (x : K) : ht (constants K x) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [Polynomial.natDegree_C, constants, RingHom.comp_apply] using
    ht_poly (Polynomial.C x)

theorem ht_gridPow (K : Type) [Field K] (i : ℕ) :
    ht (algebraMap (Polynomial K) (Aux K) (Polynomial.X ^ i)) ≤ i := by
  simpa using ht_poly ((Polynomial.X : Polynomial K) ^ i)

end Polynomial
end BoundedRank
