import FastLDMI.MM.Run
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
Only the specification uses uncosted mathematical sums. Recover them
from the scalar folds and prove the cell identity of the block algorithm.
-/

namespace FastLDMI.MM
open Finset

variable {F A : Type} {m n k a b c r h : ℕ}

theorem total_eq [AddCommMonoid F] (f : Fin m → F) : total f = ∑ i, f i := by
  have hr : (List.finRange m).toFinset = univ := by
    ext i
    simp
  rw [← hr, List.sum_toFinset f (List.nodup_finRange m), List.sum_eq_foldr,
    List.foldr_map]
  rfl

theorem sum_pairs [AddCommMonoid F] (f : Fin m × Fin n → F) :
    ∑ i, f i = ∑ i, ∑ j, f (i,j) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

def digits (a h : ℕ) : Fin (a^h) × Fin a ≃ Fin (a^(h+1)) where
  toFun := join
  invFun i := (high i, low i)
  left_inv x := by cases x; simp
  right_inv i := join_high_low i

variable [CommRing F]

/-- Ordinary matrix product, used as the postcondition. -/
def product (X : Mat F m k) (Y : Mat F k n) : Mat F m n :=
  fun i j => ∑ l, X i l * Y l j

/-- Integral coefficient condition, interpreted in a commutative ring. -/
def Identity (w : Tables F a b c r) : Prop :=
  ∀ (i : Fin a) (p q : Fin c) (j : Fin b) (x : Fin a) (y : Fin b),
  ∑ t, w.1 t i p * w.2.1 t q j * w.2.2 t x y =
    if i = x ∧ p = q ∧ j = y then 1 else 0

def liftTensor (F : Type) [CommRing F] (w : Tensor ℤ r a b) : Tensor F r a b :=
  fun t i j => (w t i j : F)

def liftTables (F : Type) [CommRing F] (w : Tables ℤ a b c r) : Tables F a b c r :=
  (liftTensor F w.1, liftTensor F w.2.1, liftTensor F w.2.2)

theorem Identity.lift {w : Tables ℤ a b c r} (id : Identity w) :
    Identity (liftTables F w) := by
  intro i p q j x y
  let φ := Int.castRingHom F
  simpa only [liftTables, liftTensor, map_sum, map_mul, apply_ite φ, map_one, map_zero,
    φ] using congrArg φ (id i p q j x y)

namespace Program

theorem natural_val (i : ℕ) (x : A) : (natural (F := F) i).val x = (i : F) := by
  induction i with
  | zero => simp [natural, zero]
  | succ i ih => simp [natural, add, ih, one]

theorem integer_val (i : ℤ) (x : A) : (integer (F := F) i).val x = (i : F) := by
  cases i with
  | ofNat i => simp [integer, natural_val]
  | negSucc i => simp [integer, natural_val, sub, zero]

theorem load_val (w : Tables ℤ a b c r) (x : A) : (load (F := F) w).val x = liftTables F w := by
  simp only [load, coefficients, pair, pack, integer_val, liftTables]
  rfl

end Program

/-- Linear form at one low-digit block coefficient. -/
def dot (w X : Mat F a b) : F := ∑ i, ∑ j, w i j * X i j

private theorem dot_unpair (w X : Mat F a b) :
    dot w X = ∑ p : Fin a × Fin b, w p.1 p.2 * X p.1 p.2 := by
  rw [sum_pairs]
  rfl

/-- Applying the three coefficient tables realizes the scalar product
of one row and one column, without any assumption on the characteristic. -/
theorem Identity.cell {w : Tables F a b c r} (id : Identity w)
    (X : Mat F a c) (Y : Mat F c b) (i : Fin a) (j : Fin b) :
    ∑ t, (dot (w.1 t) X * dot (w.2.1 t) Y) * w.2.2 t i j =
      ∑ p, X i p * Y p j := by
  calc
    _ = ∑ t, ∑ x : Fin a × Fin c, ∑ y : Fin c × Fin b,
          (w.1 t x.1 x.2 * w.2.1 t y.1 y.2 * w.2.2 t i j) *
            (X x.1 x.2 * Y y.1 y.2) := by
      apply sum_congr rfl
      intro t _
      rw [dot_unpair, dot_unpair, sum_mul_sum, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Fin a × Fin c, ∑ y : Fin c × Fin b,
          (∑ t, w.1 t x.1 x.2 * w.2.1 t y.1 y.2 * w.2.2 t i j) *
            (X x.1 x.2 * Y y.1 y.2) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      unfold Identity at id
      simp only [id, sum_pairs]
      simp [ite_mul, ite_and]

end FastLDMI.MM
