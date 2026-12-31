import Rank2.Internal.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! A finite stopping criterion for the scalar transfer.  Its proof uses
only a triangular matrix of pairings, so works in every characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer
variable {K T : Type} [Field K] [Fintype T] [DecidableEq T]
    {C X S : Matrix T T K} {a : Matrix Unit T K} {b : Matrix T Unit K}

private theorem inverse_pair (h : Resolves C X S) (n : ℕ) :
    (1+S*C)^n * X * (1-C*X)^n = X := by
  have e : (1+S*C) * X = S := by rw [Matrix.add_mul, Matrix.one_mul, h.right]
  have f : S * (1-C*X) = X := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_iff_eq_add]
    exact h.right.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+S*C),pow_succ' (1-C*X), Matrix.mul_assoc _ (1+S*C), e,
      ← Matrix.mul_assoc _ (1-C*X), Matrix.mul_assoc _ S, f, ih]

private theorem diff_moment {n : ℕ}
    (h : ∀ k < n, a * X * (C*X)^k * b = 0) (r k : ℕ) (hr : r+k < n) :
    a * X * (1-C*X)^r * (C*X)^k * b = 0 := by
  induction r generalizing k with
  | zero => simpa using h k (by omega)
  | succ r ih =>
    rw [pow_succ, ← Matrix.mul_assoc _ _ (1-C*X), Matrix.mul_assoc _ (1-C*X), Matrix.sub_mul, Matrix.one_mul,
      ← pow_succ', Matrix.mul_sub, Matrix.sub_mul, ih _ (by omega), ih _ (by omega), sub_zero]

theorem transfer_eq_zero {n : ℕ} (h : Resolves C X S) (hr : X.rank ≤ n)
    (hm : ∀ k < n, a * X * (C*X)^k * b = 0) :
    a * S * b = 0 := by
  let V := 1+S*C
  let U := 1-C*X
  let A : Matrix (Fin (n+1)) T K := Matrix.of fun i j => (a * V^(i.val+1)) () j
  let B : Matrix T (Fin (n+1)) K := Matrix.of fun i j => (U^j.val * b) i ()
  let H := A * X * B
  have he (i j : Fin (n+1)) : H i j =
      (a * (V^(i.val+1) * X * U^j.val) * b) () () := by
    have q : H i j = (a * V^(i.val+1) * X * (U^j.val * b)) () () := by
      simp only [H,Matrix.mul_apply,A,B,Matrix.of_apply]
    simp only [q,Matrix.mul_assoc]
  have hd (i : Fin (n+1)) : H i i = (a * S * b) () () := by
    rw [he,pow_succ',Matrix.mul_assoc V,Matrix.mul_assoc V]
    have f : V * X = S := by rw [show V = 1+S*C from rfl,Matrix.add_mul, Matrix.one_mul,h.right]
    rw [inverse_pair h,f]
  have ht : H.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    let r := j.val - (i.val+1)
    have hej : j.val = i.val + 1 + r := by unfold r; omega
    have e : a * X * U^r * b = 0 := by
      simpa only [pow_zero,Matrix.mul_one] using diff_moment hm r 0 (by unfold r; omega)
    rw [he,hej,pow_add U,← Matrix.mul_assoc _ (U^(i.val+1)), inverse_pair h,
      ← Matrix.mul_assoc,e]
    rfl
  ext u v
  cases u
  cases v
  by_contra hneq
  have hu : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_of_isLowerTriangular H ht]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [hd]; exact hneq)
  have hu' := Matrix.rank_of_isUnit H hu
  have hl : H.rank ≤ n :=
    (Matrix.rank_mul_le_left _ B).trans ((Matrix.rank_mul_le_right A _).trans hr)
  rw [hu', Fintype.card_fin] at hl
  omega

end Rank2.Internal
