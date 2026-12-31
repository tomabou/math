import Rank2.Large.Quotient
import Rank2.ShiftTables

/-! The projection travels with the distinguished colour. This gives the
second batch test, with the constant term retained. The resolvent identities
certify both inverses separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer

variable {I J T B K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {C X S U : Matrix T T K} {P : Matrix I J K} {Q : Matrix I B K}
  {D : Matrix T J K} {L : Matrix I T K} {E : Matrix J I K} {W : Matrix T B K}

theorem resolve_diff {A : Matrix T T K} (hs : Resolves C X S) (hu : Resolves (C-A) X U) :
    S - U = S*A*U := by
  have h₁ : X*C*U = U-X+X*A*U := by
    have h := hu.left
    rw [Matrix.mul_sub,Matrix.sub_mul] at h
    calc
      _ = X + (X*C*U - X*A*U) - X + X*A*U := by abel
      _ = _ := by rw [h]
  have h₂ : S*C*X = S - X := eq_sub_of_add_eq' hs.right
  have h₃ := congrArg (S*C * ·) h₁
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₂,Matrix.sub_mul,Matrix.sub_mul] at h₃
  simp only [Matrix.mul_add,Matrix.mul_sub, ← Matrix.mul_assoc,h₂,Matrix.sub_mul] at h₃
  have h₄ : S - U = S*A*U + (X*C*U - (U-X+X*A*U)) +
      ((S*C*U-X*C*U) - (S*C*U - (S-X) + (S*A*U-X*A*U))) := by abel
  rw [h₄, h₃,sub_self,add_zero,h₁,sub_self,add_zero]

def carried (E : Matrix J I K) (L : Matrix I T K) (U : Matrix T T K) (D : Matrix T J K) :=
  E - E*L*U*D*E

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem travel_left (he : E*P = 1) (hs : Resolves C X S)
    (hu : Resolves (C-D*E*L) X U) :
    carried E L U D * (P+L*S*D) = 1 := by
  have h := resolve_diff hu (A := -(D*E*L)) (by simpa using hs)
  rw [Matrix.mul_neg,Matrix.neg_mul] at h
  have e := congrArg (fun M => E*L*M*D) h
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc] at e
  simp only [carried,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_assoc,he,Matrix.mul_one]
  simp only [sub_eq_add_neg] at e ⊢
  rw [← e]
  abel

theorem moving_identity {R : Matrix J I K}
    (hs : Resolves C X S) (hu : Resolves (C-D*E*L) X U)
    (hr : R * (P+L*S*D) = 1) (hr' : R*(1-P*E) = 0) :
    (1-(P+L*S*D)*R)*(Q+L*S*W) =
      (1-P*E)*Q + (1-P*E)*L*U*(W-D*E*Q) := by
  let Y := 1-(P+L*S*D)*R
  let M := 1-P*E
  let Z := P+L*S*D
  have hy : Y*Z = 0 := by
    unfold Y Z
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ R,hr,Matrix.mul_one,sub_self]
  have hym : Y*M = M := by
    unfold Y M
    rw [Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc _ R, hr',Matrix.mul_zero,sub_zero]
  have e : L*S = M*L*U + Z*E*L*U := by
    have h := congrArg (L * ·) (resolve_diff hs hu)
    simp only [Matrix.mul_sub, Matrix.mul_assoc] at h
    simp only [M,Z,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc]
    rw [sub_eq_iff_eq_add.mp h]
    abel
  have hys : Y*(L*S) = M*L*U := by
    rw [e,Matrix.mul_add]
    simp only [← Matrix.mul_assoc,hym,hy,Matrix.zero_mul,add_zero]
  have f : Q + L*S*W = M*Q + L*S*(W - D*E*Q) + Z*E*Q := by
    simp only [M,Z,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc]
    abel
  change Y * _ = M*Q + M*L*U*_
  rw [f,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc, hym,
    ← Matrix.mul_assoc Y (L*S),hys,← Matrix.mul_assoc Y (Z*E),
    ← Matrix.mul_assoc Y Z,hy,Matrix.zero_mul,Matrix.zero_mul,add_zero]

theorem carried_zero (he : E*P = 1) : carried E L U D * (1-P*E) = 0 := by
  have hx : E*(1-P*E) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,he,Matrix.one_mul,sub_self]
  rw [carried,Matrix.sub_mul, Matrix.mul_assoc _ E,hx,Matrix.mul_zero,sub_self]

theorem projection_moves (he : E*P = 1) (hs : Resolves C X S)
    (hu : Resolves (C-D*E*L) X U) :
    (1-(P+L*S*D)*carried E L U D)*(Q+L*S*W) =
      (1-P*E)*Q + (1-P*E)*L*U*(W-D*E*Q) :=
  moving_identity hs hu (travel_left he hs hu) (carried_zero he)

end Rank2.Large

