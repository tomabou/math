import Rank2.Generic

/-!
# A factorization for the rank bound of chapter 4

Work in the ambient space, including the excluded coordinates.  The matrix
`Q` is the projection used in all three exterior tests.  The complementary
part is split into `A` (good candidates and passing inactive coordinates)
and `F` (the rows to which the rank is charged).  The feedback through A
is eliminated by a single new resolvent, whose table is constant in X.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Transfer

variable {I J T K : Type} [Field K] [Fintype T]
    {C B D X S Z W A F Q : Matrix T T K} {L : Matrix I T K} {R : Matrix T J K}

/-- The second resolvent identity, for the sign convention of chapter 2. -/
theorem resolvent_difference (hs : Resolves C X S) (hz : Resolves B X Z) :
    S = Z + Z*(C-B)*S := by
  have h₁ := congrArg (fun M => Z * B * M) hs.left
  have h₂ := congrArg (fun M => M * C * S) hz.right
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at h₁ h₂
  have h₃ := hs.left
  have h₄ := hz.right
  simp only [Matrix.mul_assoc] at h₃ h₄
  rw [Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [← h₁,← h₂]
  calc
    _ = X + X * (C * S) := h₃.symm
    _ = Z - Z * (B * X) + X * (C * S) := by rw [eq_sub_of_add_eq h₄ |>.symm]
    _ = _ := by abel

/-- A left equation with an already known regular displacement has a
unique solution. -/
theorem unique_left (hs : Resolves C X S) (hz : X + X*C*Z = Z) :
    Z = S := by
  have e := congrArg (fun M => S*C*M) hz
  simp only [Matrix.mul_add,← Matrix.mul_assoc] at e
  have h : S*C*X = S-X := eq_sub_of_add_eq' hs.right
  rw [h,Matrix.sub_mul,Matrix.sub_mul] at e
  have h' : X*C*Z = Z-X := eq_sub_of_add_eq' hz
  rw [h'] at e
  exact sub_eq_zero.mp (by
    calc
      _ = S*C*Z - ((S-X) + (S*C*Z - (Z-X))) := by abel
      _ = 0 := by rw [e, sub_self])

/-- Restricting the rows of the diagonal-block resolvent agrees with
restricting the displacement before solving. -/
theorem slice {E : Matrix T T K} (hz : Resolves B X Z)
    (hw : Resolves C (E*X) W)
    (hb : E*B = E*C*E) (he : E*E = E) (hx : E*X = X*E) :
    E*Z = W := by
  apply unique_left hw
  have he' : E*X*E = E*X := by rw [hx,Matrix.mul_assoc,he]
  have h : E*X*B = E*X*C*E := by
    calc
      _ = E*X*(E*B) := by rw [← Matrix.mul_assoc,he']
      _ = _ := by rw [hb,← Matrix.mul_assoc,← Matrix.mul_assoc,he']
  have q := congrArg (E * ·) hz.left
  simp only [Matrix.mul_add,← Matrix.mul_assoc,h] at q ⊢
  exact q

/-- If feedback through the rows gathered by A is enabled, every
vanishing test made through the uncoupled resolvent still vanishes. -/
theorem through (hz : Resolves B X Z) (hw : Resolves (B+D*A) X W)
    (h : A * Z * R = 0) : A * W * R = 0 := by
  have e := resolvent_difference hz hw
  rw [show B-(B+D*A) = -(D*A) by abel,Matrix.mul_neg,Matrix.neg_mul] at e
  have e' := congrArg (fun M => A*M*R) e
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul] at e'
  have q : A*(W*(D*A)*Z)*R = A*W*D*(A*Z*R) := by simp only [Matrix.mul_assoc]
  rw [q,h,Matrix.mul_zero,neg_zero,add_zero] at e'
  exact e'.symm

variable [DecidableEq T]

/-- Explicit factorization through the bad rows.  No ordering of the
vertices or division by any of the symbolic entries is needed. -/
theorem factor (hs : Resolves (B+D) X S) (hz : Resolves B X Z)
    (hw : Resolves (B+D*A) X W) (hQ : A + F + Q = 1)
    (hl : L*Q = 0) (hr : A*Z*R = 0) (hc : A*Z*(D*Q) = 0) :
    L*S*R = (L + L*A*W*D)*F*S*R := by
  have hr' := through hz hw hr
  have hc' := through hz hw hc
  have hd : B + D - (B+D*A) = D*F + D*Q := by
    have h := congrArg (D * ·) hQ
    rw [Matrix.mul_add,Matrix.mul_add,Matrix.mul_one] at h
    rw [add_sub_add_left_eq_sub]
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (by abel))
  have eq := congrArg (fun M => A*M*R) (resolvent_difference hs hw)
  simp only [hd, Matrix.mul_add, Matrix.add_mul] at eq
  have z : A*(W*(D*Q)*S)*R = A*W*(D*Q)*S*R := by simp only [Matrix.mul_assoc]
  rw [z,hc',Matrix.zero_mul,Matrix.zero_mul,hr',zero_add,add_zero] at eq
  calc
    L*S*R = L*(A+F+Q)*S*R := by rw [hQ,Matrix.mul_one]
    _ = L*(A*S*R) + L*F*S*R := by
      simp only [Matrix.mul_add, Matrix.add_mul, hl, add_zero,Matrix.mul_assoc]
    _ = _ := by
      rw [eq]
      simp only [Matrix.add_mul,Matrix.mul_assoc]
      abel

theorem rank_factor [Fintype J] (hs : Resolves (B+D) X S) (hz : Resolves B X Z)
    (hw : Resolves (B+D*A) X W) (hQ : A + F + Q = 1)
    (hl : L*Q = 0) (hr : A*Z*R = 0) (hc : A*Z*(D*Q) = 0) :
    (L*S*R).rank ≤ F.rank := by
  rw [factor hs hz hw hQ hl hr hc]
  exact (rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end Rank2.Forest
