import Rank2.Machine
import Rank2.Rank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The affine, factored input and its rank over the commutative function field. -/

set_option autoImplicit false
noncomputable section

namespace Rank2
open Matrix MvPolynomial

abbrev Mat (I J : Type) : Wire := Table I (Table J Scalar)
abbrev Rect (n p : ℕ) : Wire := Mat (Fin n) (Fin p)

/-- The actual input buffers are A₀, all Uᵢ, all Vᵢ. -/
abbrev Data (n p m : ℕ) : Wire :=
  Both (Rect n p) (Both (Table (Fin m) (Rect n 2)) (Table (Fin m) (Rect 2 p)))

abbrev Mask (m : ℕ) : Wire := Table (Fin m) Flag
abbrev Support (m : ℕ) := Fin m → Bool
abbrev Point (m : ℕ) : Wire := Table (Fin m) Scalar
abbrev Pol (m : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Fin m) K

namespace Support
variable {m : ℕ}

def all (m : ℕ) : Support m := fun _ => true
def drop (s : Support m) (i : Fin m) : Support m := Function.update s i false

@[simp] theorem drop_self (s : Support m) (i : Fin m) : drop s i i = false := by
  simp [drop]
theorem drop_le (s : Support m) (i : Fin m) : drop s i ≤ s := by
  intro j
  by_cases h : j = i <;> simp [drop, h]
theorem le_all (s : Support m) : s ≤ all m := fun i => by simp [all]
theorem drop_mono {s t : Support m} (h : s ≤ t) (i : Fin m) :
    drop s i ≤ drop t i := by
  intro j
  by_cases he : j = i
  · simp [he]
  · simpa [drop, he] using h j

theorem of_true {s t : Support m} (h : s ≤ t) {i : Fin m} (hi : s i = true) :
    t i = true := by
  have hi' := h i
  cases ht : t i <;> simp [hi,ht] at hi' ⊢
  exact (by decide : ¬true ≤ false) hi'

end Support

namespace Pencil

variable {n p m : ℕ} {K : Type} [Field K] {L : Type} [Field L]

def entry (a : Data n p m K) (k : Fin m) (i : Fin n) (j : Fin p) : K :=
  ∑ t : Fin 2, a.2.1 k i t * a.2.2 k t j

def atPoint (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    Matrix (Fin n) (Fin p) K :=
  Matrix.of fun i j => a.1 i j +
    ∑ k, if s k then x k * entry a k i j else 0

def symbolic (a : Data n p m K) (s : Support m) :
    Matrix (Fin n) (Fin p) (Pol m K) :=
  Matrix.of fun i j => C (a.1 i j) +
    ∑ k : Fin m, if s k then X k * C (entry a k i j) else 0

def rank (a : Data n p m K) (s : Support m) : ℕ := fracRank (symbolic a s)

def numeric (a : Data n p m K) (s : Support m) (x : Fin m → K) : ℕ :=
  (atPoint a s x).rank

def eraseVars (s : Support m) : Pol m K →+* Pol m K :=
  eval₂Hom C fun i => if s i then X i else 0

theorem symbolic_erase (a : Data n p m K) {s t : Support m} (h : s ≤ t) :
    (symbolic a t).map (eraseVars s) = symbolic a s := by
  apply Matrix.ext
  intro i j
  simp only [symbolic, Matrix.map_apply, Matrix.of_apply, eraseVars, map_add, map_sum,
    MvPolynomial.eval₂Hom_C]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hs : s k = true
  · simp [hs, Support.of_true h hs]
  · simp [hs, apply_ite]

theorem symbolic_eval (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    (symbolic a s).map (MvPolynomial.eval x) = atPoint a s x := by
  apply Matrix.ext
  intro i j
  simp [symbolic, atPoint, apply_ite]

theorem numeric_le (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    numeric a s x ≤ rank a s := by
  unfold numeric rank
  rw [← symbolic_eval]
  exact specialization_le _ _

theorem rank_mono (a : Data n p m K) : Monotone (rank a) := by
  intro s t h
  unfold rank
  rw [← symbolic_erase a h]
  exact fracRank_map_le _ _

/-- The value at the same point after switching off one coordinate loses at
most the width of the coefficient factor. -/
theorem update_one (a : Data n p m K) (s : Support m) (i : Fin m) (x : Fin m → K) :
    numeric a s x ≤ numeric a (Support.drop s i) x + 2 := by
  let u := Matrix.of fun l k => (if s i then x i else 0) * a.2.1 i l k
  let v := Matrix.of (a.2.2 i)
  have h : atPoint a s x = atPoint a (Support.drop s i) x + u * v := by
    ext l j
    simp only [atPoint, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, u, v]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    conv_rhs =>
      lhs
      rhs
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have e : ∀ k ∈ (Finset.univ : Finset (Fin m)).erase i,
        Support.drop s i k = s k := fun k hk =>
      Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    simp only [Support.drop_self, Bool.false_eq_true, ↓reduceIte, add_zero, mul_assoc]
    simp only [← Finset.mul_sum, ← add_assoc]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k hk => by rw [e k hk]
    · cases hs : s i <;> simp [entry]
  unfold numeric
  rw [h]
  exact rank_change_le _ u v

theorem trial_gap (a : Data n p m K) (s : Support m) (x : Fin m → K)
    (ok : numeric a s x = rank a s) (i : Fin m) :
    numeric a (Support.drop s i) x ≤ rank a (Support.drop s i) ∧
    rank a (Support.drop s i) ≤ rank a s ∧
    rank a s ≤ numeric a (Support.drop s i) x + 2 :=
  ⟨numeric_le _ _ _, rank_mono a (Support.drop_le s i), ok ▸ update_one a s i x⟩

end Pencil
end Rank2
