import Rank2.Forest.Factor

/-!
# Exterior checks and local vanishing imply a rank bound

The good components may have arbitrary sizes.  The whole set of passing
inactive coordinates can be included as a single block with input projector
zero.  Only the bad components incur rank, irrespective of their sizes.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Transfer

variable {I J T H K : Type} [Field K] [Fintype T] [Fintype H]
    {C B X S Z W F Q : Matrix T T K} {L : Matrix I T K} {R : Matrix T J K}
    {E A U : H → Matrix T T K}

structure Checks (C : Matrix T T K) (R : Matrix T J K) (Q : Matrix T T K)
    (E A U : H → Matrix T T K) : Prop where
  idem : ∀ i, E i * E i = E i
  orth : ∀ i j, i ≠ j → E i * E j = 0
  outSupport : ∀ i, A i * E i = A i
  inSupport : ∀ i, U i * E i = U i
  input : ∀ i, E i * R = U i * R
  exterior : ∀ i, (E i - U i) * C * Q = (E i - U i) * C * E i * Q

def diagonalPart (C : Matrix T T K) (E : H → Matrix T T K) :=
  ∑ i, E i * C * E i

theorem Checks.slice_eq (h : Checks C R Q E A U) (i : H) :
    E i * diagonalPart C E = E i * C * E i := by
  classical
  rw [diagonalPart, Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.idem]
  · intro j _ hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,h.orth _ _ hj.symm,
      Matrix.zero_mul, Matrix.zero_mul]
  · simp

theorem Checks.outside (h : Checks C R Q E A U) (i : H) :
    E i * ((C - diagonalPart C E)*Q) = U i * ((C - diagonalPart C E)*Q) := by
  have e : U i * diagonalPart C E = U i * C * E i := by
    calc
      _ = U i * (E i * diagonalPart C E) := by rw [← Matrix.mul_assoc, h.inSupport]
      _ = _ := by rw [h.slice_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,h.inSupport]
  have f := h.exterior i
  simp only [Matrix.sub_mul] at f
  simp only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, e, h.slice_eq]
  apply sub_eq_iff_eq_add.mpr
  exact (sub_eq_iff_eq_add.mp f).trans (by abel)

theorem slice_retains {e : Matrix T T K} (h : Resolves C (e*X) W)
    (he : e*e = e) (hx : e*X = X*e) :
    W*e = W := by
  have h₁ := congrArg (· * e) h.right
  rw [Matrix.add_mul,Matrix.mul_assoc (W*C),show e*X*e=e*X by
    rw [hx,Matrix.mul_assoc,he], h.right] at h₁
  exact h₁.symm

theorem Checks.drop (h : Checks C R Q E A U)
    (hz : Resolves (diagonalPart C E) X Z)
    (hx : ∀ i, E i * X = X * E i)
    {Y : H → Matrix T T K} (hy : ∀ i, Resolves C (E i * X) (Y i))
    (hh : ∀ i, A i * Y i * U i = 0)
    {J' : Type} {N : Matrix T J' K} (hn : ∀ i, E i * N = U i * N) :
    (∑ i, A i) * Z * N = 0 := by
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := slice hz (hy i) (h.slice_eq i) (h.idem i) (hx i)
  have d := slice_retains (hy i) (h.idem i) (hx i)
  calc
    _ = A i * (E i * Z) * N := by rw [← Matrix.mul_assoc, h.outSupport]
    _ = A i * (Y i * E i) * N := by rw [e,d]
    _ = A i * Y i * (E i * N) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hn,← Matrix.mul_assoc,hh,Matrix.zero_mul]

/-- For each good block, use only its own displacement. Compare the two
exterior tables, then pass to the bad-row factorization. -/
theorem Checks.rank_le [DecidableEq T] [Fintype J]
    (h : Checks C R Q E A U)
    (hs : Resolves C X S)
    (hz : Resolves (diagonalPart C E) X Z)
    (hw : Resolves (diagonalPart C E + (C - diagonalPart C E) * (∑ i, A i)) X W)
    (hx : ∀ i, E i * X = X * E i)
    {Y : H → Matrix T T K} (hy : ∀ i, Resolves C (E i * X) (Y i))
    (hh : ∀ i, A i * Y i * U i = 0)
    (hp : (∑ i, A i) + F + Q = 1) (hl : L * Q = 0) :
    (L*S*R).rank ≤ F.rank :=
  rank_factor (by rw [add_sub_cancel]; exact hs) hz hw hp hl
    (h.drop hz hx hy hh h.input) (h.drop hz hx hy hh h.outside)

end Rank2.Forest
