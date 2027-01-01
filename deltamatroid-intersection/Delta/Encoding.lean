module

public import Delta.Quadratic

/-!
A contraction representation of the two twists. At a twisted element
exchange the row of A with the row of the identity. The auxiliary
variables used at run time are eliminated by an identity block.
-/
@[expose] public section

namespace Delta
open Matrix Sum Finset Polynomial Mode
open scoped symmDiff
noncomputable section

variable {E K : Type*} [DecidableEq E] [Fintype E] [Field K]

def side (A : Matrix E E K) (S : Finset E) : Matrix E E K :=
  of fun i j => if i ∈ S then (1 : Matrix E E K) i j else A i j

def mate (A : Matrix E E K) (S : Finset E) : Matrix E E K :=
  of fun i j => if i ∈ S then A i j else (1 : Matrix E E K) i j

def mask (A : Matrix E E K) (U : Finset E) : Matrix E E K :=
  of fun i j => if i ∈ U then A i j else (1 : Matrix E E K) i j

theorem det_masked (A : Matrix E E K) (U : Finset E) :
    (mask A U).det = (principal A U).det := by
  rw [det_mask _ U 1 (by intro i hi j; simp [mask, hi]), one_pow, mul_one]
  congr 1
  ext i j
  exact ite_eq_left i.property

theorem side_skew (A : Matrix E E K) (S : Finset E) (h : Aᵀ = -A) :
    (side A S)ᵀ * mate A S + (mate A S)ᵀ * side A S = 0 := by
  calc
    _ = Aᵀ * 1 + 1 * A := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S <;> simp [side, mate, hk, Matrix.one_apply, eq_comm,
        add_comm]
    _ = 0 := by rw [Matrix.mul_one, Matrix.one_mul, h, neg_add_cancel]

omit [Fintype E] in
theorem side_choice (A : Matrix E E K) (U S : Finset E) (i j : E) :
    (if i ∈ U then side A S i j else mate A S i j) = mask A (U ∆ S) i j := by
  by_cases hu : i ∈ U <;> by_cases hs : i ∈ S <;>
    simp [side, mate, mask, mem_symmDiff, hu, hs]

namespace Input

variable (I : Input E K)

def high : Matrix (Pair E) (Pair E) K :=
  fromBlocks (side I.A (I.decode I.S)) 0 0 (side I.B (I.decode I.T))

def lowRows : Matrix (Pair E) (Pair E) K :=
  fromBlocks (mate I.A (I.decode I.S)) 0 0 (mate I.B (I.decode I.T))

theorem polar : Iso I.high I.lowRows := by
  unfold Iso high lowRows
  rw [fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    side_skew _ _ I.skewA, side_skew _ _ I.skewB, fromBlocks_zero]

theorem polar_poly : Iso (I.high.map C) (I.lowRows.map C) := by
  have h := congrArg (fun M : Matrix (Pair E) (Pair E) K => M.map C) I.polar
  simp only [Matrix.map_add _ (map_add C), Matrix.map_mul, transpose_map,
    Matrix.map_zero _ (map_zero C)] at h
  exact h

def mono (α : E → K) (i : E) : K[X] := X ^ I.rho i * C (α i)

def global (α : E → K) (σ : E → Mode) : Matrix (Pair E) (Pair E) K[X] :=
  pick (I.high.map C) (cross (I.lowRows.map C) (I.mono α)) σ

def D (α : E → K) (σ : E → Mode) := (I.global α σ).det

theorem independent (U : Finset E) :
    (pick I.high I.lowRows (done U)).det ≠ 0 ↔ I.Feas (I.decode U) := by
  have h : pick I.high I.lowRows (done U) = fromBlocks
      (mask I.A (U ∆ I.decode I.S)) 0 0 (mask I.B (U ∆ I.decode I.T)) := by
    ext (i|i) (j|j) <;> by_cases hi : i ∈ U <;>
      simp [pick, high, lowRows, done, key, hi, ← side_choice]
  rw [h, det_fromBlocks_zero₂₁, det_masked, det_masked, mul_ne_zero_iff, I.normalized]

private def swapDrop (U : Finset E) : Equiv.Perm (Pair E) :=
  let f := fun i : Pair E => if key i ∈ U then i else i.swap
  have h : Function.Involutive f := by
    rintro (i|i) <;> by_cases hi : i ∈ U <;> simp [f, key, hi]
  ⟨f, f, h, h⟩

private def signed (U : Finset E) (α : E → K) (i : Pair E) : K :=
  if key i ∈ U then 1 else i.elim α (fun e => -α e)

theorem end_constant (U : Finset E) (α : E → K) :
    (pick I.high (cross I.lowRows α) (done U)).det ≠ 0 ↔
    I.Feas (I.decode U) ∧ ∀ e ∉ U, α e ≠ 0 := by
  let M := pick I.high I.lowRows (done U)
  have h : pick I.high (cross I.lowRows α) (done U) =
      of (fun i j => signed U α i * M.submatrix (swapDrop U) id i j) := by
    ext (i|i) j <;> by_cases hi : i ∈ U <;>
      simp [signed, M, pick, cross, key, done, hi, swapDrop]
  have hp : (∏ i, signed U α i) ≠ 0 ↔ ∀ e ∉ U, α e ≠ 0 := by
    rw [prod_ne_zero_iff]
    constructor
    · intro h e he
      simpa [signed, key, he] using h (inl e) (mem_univ _)
    · rintro hh (i|i) _ <;> by_cases hi : i ∈ U <;>
        simp [signed, key, hi, fun h => hh i h]
  have hn : ((Equiv.Perm.sign (swapDrop U) : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (swapDrop U)) with he | he <;> simp [he]
  rw [h, det_mul_column, det_permute, mul_ne_zero_iff, hp, mul_ne_zero_iff, independent]
  tauto

/-- Terminal factorization. Negative signs from exchanges are kept in the
constant matrix over K. -/
theorem end_det (U : Finset E) (α : E → K) :
    I.D α (done U) = C (pick I.high (cross I.lowRows α) (done U)).det *
      X ^ (2 * I.loss U) := by
  let d := fun i : Pair E => if key i ∈ U then 0 else I.rho (key i)
  let M := pick I.high (cross I.lowRows α) (done U)
  have h : I.global α (done U) = of fun i j => (X : K[X]) ^ d i * M.map C i j := by
    ext (i|i) j <;> by_cases hi : i ∈ U <;>
      simp [global, M, d, pick, done, cross, key, mono, hi, mul_assoc]
  have hd : ∑ i, d i = 2 * I.loss U := by
    rw [Fintype.sum_sum_type, two_mul]; rfl
  rw [D, h, det_mul_column, prod_pow_eq_pow_sum, hd, mul_comm, C.map_det]
  rfl

theorem end_ne_zero (U : Finset E) (α : E → K) :
    I.D α (done U) ≠ 0 ↔ I.Feas (I.decode U) ∧ ∀ e ∉ U, α e ≠ 0 := by
  rw [end_det, mul_ne_zero_iff, C_ne_zero, end_constant, and_iff_left (pow_ne_zero _ X_ne_zero)]

theorem end_ord {U : Finset E} {α : E → K} (h : I.D α (done U) ≠ 0) :
    ord (I.D α (done U)) = ↑(2 * I.loss U) := by
  rw [end_det]
  exact trailingDegree_C_mul_X_pow _ ((I.end_constant U α).mpr ((I.end_ne_zero U α).mp h))

end Input
end
end Delta
