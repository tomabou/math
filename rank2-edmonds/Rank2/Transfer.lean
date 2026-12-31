import Rank2.Resolvent

/-! An exact rank-gain formula over the ground field or a function field.
Both outer factors are retained, so the same lemma works at a partial pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Transfer
open Matrix Compress
variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]

def shift (A : Matrix I J K) (U : Matrix I T K) (X : Matrix T T K) (V : Matrix T J K) :=
  A + U*X*V

def feedback (P : Matrix J I K) (U : Matrix I T K) (V : Matrix T J K) :=
  -(V*P*U)

def keep (P : Matrix J I K) (U : Matrix I T K) (V : Matrix T J K) (S : Matrix T T K) :=
  P - P*U*S*V*P

def residual (A : Matrix I J K) (P : Matrix J I K) := A - A*P*A

variable {A : Matrix I J K} {P : Matrix J I K} {U : Matrix I T K} {V : Matrix T J K}
  {X S : Matrix T T K}

theorem shift_keep (A : Matrix I J K) (h : Resolves (feedback P U V) X S) :
    shift A U X V * keep P U V S = A*P + left A P U*S*V*P := by
  have e : X*V*P*U*S = X-S := by
    have e := h.left
    simp only [feedback,Matrix.mul_neg,Matrix.neg_mul, ← Matrix.mul_assoc,
      ← sub_eq_add_neg] at e
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp e).symm
  simp only [shift,keep,left,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have q := congrArg (fun M => M*(V*P)) e
  simp only [Matrix.sub_mul,Matrix.mul_assoc] at q
  rw [q, Matrix.mul_sub]
  abel

theorem keep_shift (A : Matrix I J K) (h : Resolves (feedback P U V) X S) :
    keep P U V S * shift A U X V = P*A + P*U*S*right A P V := by
  have e : S*V*P*U*X = X-S := by
    have e := h.right
    simp only [feedback,Matrix.mul_neg,Matrix.neg_mul, ← Matrix.mul_assoc,
      ← sub_eq_add_neg] at e
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp e).symm
  simp only [shift,keep,right,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub, ← Matrix.mul_assoc]
  have q := congrArg (fun M => P*U*M) e
  simp only [Matrix.mul_sub,← Matrix.mul_assoc] at q
  rw [q, Matrix.sub_mul]
  abel

omit [Fintype T] in
theorem right_zero (hp : P*A*P = P) (V : Matrix T J K) : right A P V * P = 0 := by
  rw [right,Matrix.sub_mul,Matrix.mul_assoc V, Matrix.mul_assoc V,hp,sub_self]

omit [Fintype T] in
theorem left_zero (hp : P*A*P = P) (U : Matrix I T K) : P * left A P U = 0 := by
  simp only [left,Matrix.mul_sub,← Matrix.mul_assoc,hp,sub_self]

theorem outer (hp : P*A*P = P) (h : Resolves (feedback P U V) X S) :
    keep P U V S * shift A U X V * keep P U V S = keep P U V S := by
  have e : keep P U V S * A * P = keep P U V S := by
    simp only [keep,Matrix.sub_mul,Matrix.mul_assoc,
      show P*(A*P) = P by rw [← Matrix.mul_assoc,hp]]
  have d : keep P U V S * left A P U = 0 := by
    simp only [keep, Matrix.sub_mul, Matrix.mul_assoc, left_zero hp,Matrix.mul_zero,sub_self]
  rw [Matrix.mul_assoc,shift_keep A h,Matrix.mul_add,← Matrix.mul_assoc,e]
  simp only [← Matrix.mul_assoc,d,Matrix.zero_mul,add_zero]

theorem keep_rank (hp : P*A*P = P) (h : Resolves (feedback P U V) X S) :
    (keep P U V S).rank = P.rank := by
  have e : keep P U V S * A * P = keep P U V S := by
    simp only [keep, Matrix.sub_mul, Matrix.mul_assoc,
      show P*(A*P) = P by rw [← Matrix.mul_assoc,hp]]
  have d : P * shift A U X V * keep P U V S = P := by
    rw [Matrix.mul_assoc,shift_keep A h,Matrix.mul_add,← Matrix.mul_assoc,hp]
    simp only [← Matrix.mul_assoc,left_zero hp,Matrix.zero_mul,add_zero]
  refine Nat.le_antisymm ?_ ?_
  · exact (congrArg Matrix.rank e).symm.le.trans (Matrix.rank_mul_le_right _ _)
  · exact (congrArg Matrix.rank d).symm.le.trans (Matrix.rank_mul_le_right _ _)

theorem shift_residual (A : Matrix I J K) (h : Resolves (feedback P U V) X S) :
    residual (shift A U X V) (keep P U V S) =
      residual A P + left A P U * S * right A P V := by
  have e : S*V*P*U*X = X-S := by
    have e := h.right
    simp only [feedback,Matrix.mul_neg,Matrix.neg_mul, ← Matrix.mul_assoc,
      ← sub_eq_add_neg] at e
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp e).symm
  have d : left A P U*S*V*P*(U*X*V) = left A P U*(X-S)*V := by
    simp only [Matrix.mul_assoc] at e ⊢
    rw [← e]
    simp only [Matrix.mul_assoc]
  rw [residual,shift_keep A h,Matrix.add_mul]
  unfold shift
  rw [Matrix.mul_add (left A P U*S*V*P),d]
  simp only [residual,left,right, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
      ← Matrix.mul_assoc]
  abel

theorem gain (ha : A*P*A = A) (hp : P*A*P = P) (h : Resolves (feedback P U V) X S) :
    (shift A U X V).rank = A.rank + (left A P U * S * right A P V).rank := by
  have hA : P.rank = A.rank := Nat.le_antisymm (inner_rank hp) (inner_rank ha)
  have hz : residual A P = 0 := by rw [residual,ha,sub_self]
  have e := shift_residual A h
  rw [hz,zero_add] at e
  rw [split_rank (outer hp h),keep_rank hp h,hA]
  exact congrArg (fun M => A.rank + Matrix.rank M) e

end Rank2.Transfer
