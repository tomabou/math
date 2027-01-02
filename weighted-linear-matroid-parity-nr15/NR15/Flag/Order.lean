import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Ring

/-!
LF3. We grade all variables of side children by total degree, viewing
a polynomial as a polynomial in a single grading variable. Coefficients
can themselves lie in a multivariate polynomial ring. No extraction of
polynomial coefficients is used by the running program.
-/
set_option autoImplicit false

namespace NR15.Flag.Order
open Polynomial
variable {K : Type*} [CommRing K] {F P G Q : K[X]} {i j n : ℕ}

/-- In contrast to natTrailingDegree this is valid at the zero
polynomial, which has infinite valuation for our purposes. -/
def Low (P : K[X]) (i : ℕ) := ∀ n < i, P.coeff n = 0

theorem start (P : K[X]) : Low P P.natTrailingDegree :=
  fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h

theorem empty (P : K[X]) : Low P 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Low.mono (h : Low P i) (b : j ≤ i) : Low P j :=
  fun n l => h n (l.trans_le b)

theorem Low.sub (p : Low P i) (q : Low Q i) : Low (P-Q) i :=
  fun n h => by rw [coeff_sub,p n h,q n h,sub_zero]

theorem Low.mul (p : Low P i) (q : Low Q j) : Low (P*Q) (i+j) := by
  intro n h
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ m
  obtain rfl := Finset.mem_antidiagonal.mp m
  by_cases r : a < i
  · rw [p _ r,zero_mul]
  · rw [q _ (by omega : b < j),mul_zero]

theorem Low.right (p : Low P i) (Q : K[X]) : Low (P*Q) i := p.mul (empty Q)

theorem Low.left (q : Low Q i) (P : K[X]) : Low (P*Q) i := by
  rw [mul_comm]
  exact q.right _

theorem Low.product (p : Low P i) (q : Low Q j) :
    (P*Q).coeff (i+j) = P.coeff i * Q.coeff j := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (i,j) ?_ (fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim)
  rintro ⟨a,b⟩ m n
  have u := Finset.mem_antidiagonal.mp m
  have neq : ¬ (a=i ∧ b=j) := fun r => n (Prod.ext r.1 r.2)
  by_cases r : a < i
  · rw [p _ r,zero_mul]
  · rw [q _ (by omega : b < j),mul_zero]

variable [IsDomain K]

/-- A unit-valued test attains the lowest possible combined order. -/
theorem split (eq : F*Q = P*G) (f : F ≠ 0) (q : Q.coeff 0 ≠ 0) :
    P ≠ 0 ∧ G ≠ 0 ∧ P.natTrailingDegree + G.natTrailingDegree = F.natTrailingDegree := by
  have u : Q ≠ 0 := fun z => q (by rw [z,coeff_zero])
  have m : P*G ≠ 0 := eq ▸ mul_ne_zero f u
  have a := left_ne_zero_of_mul m
  have b := right_ne_zero_of_mul m
  refine ⟨a,b,?_⟩
  have t := congrArg natTrailingDegree eq
  rw [natTrailingDegree_mul f u,natTrailingDegree_mul a b,
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero q),add_zero] at t
  exact t.symm

theorem bound (eq : F*Q = P*G) (p : P ≠ 0) :
    Low G (F.natTrailingDegree-P.natTrailingDegree) := by
  by_cases g : G = 0
  · rw [g]
    exact fun _ _ => coeff_zero _
  have h : F*Q ≠ 0 := eq.symm ▸ mul_ne_zero p g
  have t := le_natTrailingDegree_mul h
  rw [eq,natTrailingDegree_mul p g] at t
  exact (start G).mono (by omega)

theorem leading (eq : F*Q = P*G) (h : P.natTrailingDegree ≤ F.natTrailingDegree)
    (p : P ≠ 0) :
    F.trailingCoeff * Q.coeff 0 =
      P.trailingCoeff * G.coeff (F.natTrailingDegree - P.natTrailingDegree) := by
  have e := (start P).product (bound eq p)
  rw [Nat.add_sub_of_le h,← eq] at e
  exact ((start F).product (empty Q)).symm.trans e

end NR15.Flag.Order
