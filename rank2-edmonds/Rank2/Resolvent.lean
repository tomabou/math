import Rank2.Compression

/-! Resolvents with a certificate for a regular displacement. The algebraic
identities here never appeal to the value assigned to a singular inverse. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Transfer
open Matrix
variable {T I J K : Type} [Field K] [Fintype T]
  {C X Y Z S W : Matrix T T K}

structure Resolves (C X S : Matrix T T K) : Prop where
  left : X + X*C*S = S
  right : X + S*C*X = S

theorem zero (C : Matrix T T K) : Resolves C 0 0 := by constructor <;> simp

section Units
variable [DecidableEq T]

def regular (C X : Matrix T T K) := IsUnit (1 - C*X)
def res (C X : Matrix T T K) := X * (1 - C*X)⁻¹

theorem Resolves.inv_right (h : Resolves C X S) : (1-C*X)*(1+C*S) = 1 := by
  have e : C*X+C*X*(C*S) = C*S := by
    simpa only [Matrix.mul_add,Matrix.mul_assoc] using congrArg (C * ·) h.left
  rw [Matrix.sub_mul, Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,e,add_sub_cancel_right]

theorem Resolves.regular (h : Resolves C X S) : regular C X :=
  isUnit_of_mul_isUnit_left (h.inv_right.symm ▸ isUnit_one : IsUnit ((1-C*X)*(1+C*S)))

theorem Resolves.res_eq (h : Resolves C X S) : res C X = S := by
  unfold res
  rw [Matrix.inv_eq_right_inv h.inv_right, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, h.left]

theorem of_regular (h : regular C X) : Resolves C X (res C X) := by
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp h
  have e := Matrix.mul_nonsing_inv _ hi
  have d := Matrix.nonsing_inv_mul _ hi
  unfold res
  constructor
  · rw [Matrix.sub_mul, Matrix.one_mul,sub_eq_iff_eq_add] at e
    nth_rw 1 [← Matrix.mul_one X]
    simp only [Matrix.mul_assoc] at e ⊢
    rw [← Matrix.mul_add, ← e]
  · rw [Matrix.mul_sub, Matrix.mul_one,sub_eq_iff_eq_add] at d
    nth_rw 1 [← Matrix.mul_one X]
    simp only [Matrix.mul_assoc] at d ⊢
    rw [← Matrix.mul_add, ← d]

end Units

def advance (C S : Matrix T T K) := C + C*S*C

theorem Resolves.compose (h : Resolves C X S) (d : Resolves (advance C S) Y W) :
    Resolves C (X+Y) (S + (W + S*C*W + W*C*S + S*C*W*C*S)) := by
  have hl : X*C*S = S-X := eq_sub_of_add_eq' h.left
  have hr : S*C*X = S-X := eq_sub_of_add_eq' h.right
  have dl : Y*C*W + Y*C*S*C*W = W-Y := by
    simpa only [advance, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc] using
      eq_sub_of_add_eq' d.left
  have dr : W*C*Y + W*C*S*C*Y = W-Y := by
    simpa only [advance, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc] using
      eq_sub_of_add_eq' d.right
  have dl' := congrArg (fun M => M*C*S) dl
  have dr' := congrArg (fun M => S*C*M) dr
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    ← Matrix.mul_assoc] at dl' dr'
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.sub_mul]
    rw [eq_sub_of_add_eq' dl',eq_sub_of_add_eq' dl]
    abel
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        show S*(C*X) = S-X by rw [← Matrix.mul_assoc,hr], Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [eq_sub_of_add_eq' dr',eq_sub_of_add_eq' dr]
    abel

end Rank2.Transfer
