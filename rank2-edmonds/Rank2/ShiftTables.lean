import Rank2.Transfer

/-! The effect of a regular move and of completing the new pivot on
the three tables. Only ordinary rectangular products are used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Transfer
open Matrix Compress

variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
    {P : Matrix J I K} {U : Matrix I T K} {V : Matrix T J K}
    {X S : Matrix T T K}

omit [Fintype I] [Fintype J] in
def moveL (C S : Matrix T T K) (L : Matrix I T K) := L + L*S*C

omit [Fintype I] [Fintype J] in
def moveR (C S : Matrix T T K) (R : Matrix T J K) := R + C*S*R

theorem feedback_after (P : Matrix J I K) (U : Matrix I T K) (V : Matrix T J K)
    (S : Matrix T T K) :
    feedback (keep P U V S) U V = advance (feedback P U V) S := by
  simp only [feedback,keep,advance,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_assoc]
  abel

theorem left_after (A : Matrix I J K) (h : Resolves (feedback P U V) X S) :
    left (shift A U X V) (keep P U V S) U = moveL (feedback P U V) S (left A P U) := by
  rw [left,← Matrix.mul_assoc,shift_keep A h]
  simp only [moveL,left,feedback,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_neg,Matrix.mul_assoc]
  abel

theorem right_after (A : Matrix I J K) (h : Resolves (feedback P U V) X S) :
    right (shift A U X V) (keep P U V S) V = moveR (feedback P U V) S (right A P V) := by
  rw [right,Matrix.mul_assoc,keep_shift A h]
  simp only [moveR,right,feedback,Matrix.mul_add,Matrix.mul_sub,Matrix.neg_mul,Matrix.mul_assoc]
  abel

omit [Fintype I] [Fintype J] in
theorem move_transfer (C S W : Matrix T T K) (L : Matrix I T K) (R : Matrix T J K) :
    L*(S + (W + S*C*W + W*C*S + S*C*W*C*S))*R =
    L*S*R + moveL C S L * W * moveR C S R := by
  simp only [moveL,moveR,Matrix.mul_add,Matrix.add_mul, Matrix.mul_assoc]
  abel


variable {A : Matrix I J K} {D : Matrix J I K}

/-- The new generalized inverse following a pivot of the residual. -/
def finish (A : Matrix I J K) (P D : Matrix J I K) :=
  P + (D - P*A*D) - (D - P*A*D)*A*P

omit [Fintype T] in
theorem finish_apply (U : Matrix I T K) :
    finish A P D * U = P*U + (D - P*A*D) * left A P U := by
  simp only [finish,left,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

omit [Fintype T] in
theorem apply_finish (V : Matrix T J K) :
    V * finish A P D = V*P + right A P V * (D - D*A*P) := by
  simp only [finish,right,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem ap_finish (A : Matrix I J K) (P D : Matrix J I K) :
    A * finish A P D = A*P + residual A P * D - residual A P * D * A * P := by
  simp only [finish,residual,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]

theorem finish_exact (hd : residual A P * D * residual A P = residual A P) :
    A * finish A P D * A = A := by
  have hh : A * finish A P D * A = A*P*A + residual A P * D * residual A P := by
    rw [ap_finish]
    simp only [residual,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [hh,hd,residual,add_sub_cancel]

omit [Fintype T] in
theorem left_finish (A : Matrix I J K) (P D : Matrix J I K) (U : Matrix I T K) :
    left A (finish A P D) U = left A P U - residual A P * D * left A P U := by
  rw [left,finish_apply]
  simp only [left,residual,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]
  abel

omit [Fintype T] in
theorem right_finish (A : Matrix I J K) (P D : Matrix J I K) (V : Matrix T J K) :
    right A (finish A P D) V = right A P V - right A P V * D * residual A P := by
  rw [right,apply_finish]
  simp only [right,residual,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

omit [Fintype T] in
theorem feedback_finish (A : Matrix I J K) (P D : Matrix J I K)
    (U : Matrix I T K) (V : Matrix T J K) :
    feedback (finish A P D) U V = feedback P U V - right A P V * D * left A P U := by
  rw [feedback,apply_finish]
  simp only [feedback,left,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

end Rank2.Transfer
