import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scalar heights used in the cost bound

The same interface measures logarithmic numerator/denominator size over the
rationals and numerator/denominator degree over a rational function field.
The determinant inequality concerns the mathematical value of a determinant.
It does not give an operation for computing one.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

/-- Bounds used by algorithms independently of the representation of scalars. -/
class Height (F : Type) [Field F] where
  ht : F → ℕ
  ht_zero : ht 0 = 0
  ht_one : ht 1 = 0
  ht_neg (x : F) : ht (-x) = ht x
  ht_inv (x : F) : ht x⁻¹ ≤ ht x
  ht_add (x y : F) : ht (x+y) ≤ ht x + ht y + 1
  ht_mul (x y : F) : ht (x*y) ≤ ht x + ht y
  ht_det {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n F} {H : ℕ}
    (h : ∀ i j, ht (A i j) ≤ H) :
    ht A.det ≤ (Fintype.card n + 1)^3 * (H+1)

export Height (ht ht_zero ht_one ht_neg ht_inv ht_add ht_mul ht_det)
attribute [simp] ht_zero ht_one ht_neg

variable {F : Type} [Field F] [Height F]

theorem ht_sub (x y : F) : ht (x-y) ≤ ht x + ht y + 1 := by
  rw [sub_eq_add_neg]
  simpa only [ht_neg] using ht_add x (-y)

theorem ht_div (x y : F) : ht (x/y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (ht_mul _ _).trans (Nat.add_le_add_left (ht_inv y) _)

theorem ht_finset_sum {ι : Type} {s : Finset ι} {a : ι → F} {H : ℕ}
    (h : ∀ i ∈ s, ht (a i) ≤ H) :
    ht (∑ i ∈ s, a i) ≤ s.card * (H+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    exact (ht_add _ _).trans (by omega)

theorem ht_sum {ι : Type} [Fintype ι] {a : ι → F} {H : ℕ}
    (h : ∀ i, ht (a i) ≤ H) :
    ht (∑ i, a i) ≤ Fintype.card ι * (H+1) :=
  ht_finset_sum (fun i _ => h i)

/-- Every inverse entry is a ratio of two determinants of the same order. -/
def invHeight (n H : ℕ) := 2 * ((n+1)^3 * (H+1))

theorem invHeight_mono {n m H K : ℕ} (hn : n ≤ m) (hH : H ≤ K) :
    invHeight n H ≤ invHeight m K := by
  unfold invHeight
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))

theorem ht_invMatrix {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n F}
    {H : ℕ} (h : ∀ i j, ht (A i j) ≤ H) (i j : n) :
    ht (A⁻¹ i j) ≤ invHeight (Fintype.card n) H := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply, invHeight, two_mul]
  refine (ht_mul _ _).trans (Nat.add_le_add ((ht_inv _).trans (ht_det h)) (ht_det ?_))
  intro k l
  by_cases hk : k = j
  · subst k
    by_cases hl : l = i <;> simp [hl]
  · simpa [Matrix.updateRow_ne hk] using h k l

end BoundedRank
