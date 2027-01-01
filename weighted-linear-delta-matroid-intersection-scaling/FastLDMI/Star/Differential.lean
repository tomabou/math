import FastLDMI.Star.Resolvent

/-!
# Product rule for parameter variations

A field derivation is sufficient. In particular no smoothness of the
input field is assumed. Constant entries can be in any subfield killed
by the derivations.
-/

open LDMI Matrix Finset
open scoped Matrix
namespace FastLDMI.Star

structure Differential (F : Type) [Field F] where
  d : F →+ F
  prod : ∀ x y, d (x*y) = d x * y + x * d y

namespace Differential
variable {V F : Type} [Field F] (D : Differential F)

@[simp] theorem one : D.d 1 = 0 := by
  have h := D.prod 1 1
  simp at h
  exact h

def vec (v : V → F) := fun i => D.d (v i)
def mat (M : Square V F) : Square V F := M.map D.d

@[simp] theorem vec_apply (v : V → F) (i : V) : D.vec v i = D.d (v i) := rfl
@[simp] theorem mat_apply (A : Square V F) (i j : V) : D.mat A i j = D.d (A i j) := rfl

@[simp] theorem vec_zero : D.vec (0 : V → F) = 0 := by ext; simp
@[simp] theorem mat_zero : D.mat (0 : Square V F) = 0 := by ext; simp

theorem vec_add (x y : V → F) : D.vec (x+y) = D.vec x + D.vec y := by ext; simp
theorem vec_sub (x y : V → F) : D.vec (x-y) = D.vec x - D.vec y := by ext; simp
theorem vec_smul (a : F) (x : V → F) : D.vec (a • x) = D.d a • x + a • D.vec x := by
  ext i; simp [D.prod]
theorem mat_add (A B : Square V F) : D.mat (A+B) = D.mat A + D.mat B := by ext; simp
theorem mat_smul (a : F) (A : Square V F) :
    D.mat (a • A) = D.d a • A + a • D.mat A := by ext; simp [D.prod]

variable [Fintype V]

theorem dot (x y : V → F) :
    D.d (x ⬝ᵥ y) = D.vec x ⬝ᵥ y + x ⬝ᵥ D.vec y := by
  simp only [dotProduct,map_sum,D.prod,sum_add_distrib,vec_apply]

theorem mv (A : Square V F) (x : V → F) :
    D.vec (A *ᵥ x) = D.mat A *ᵥ x + A *ᵥ D.vec x := by
  ext i
  exact D.dot (A i) x

theorem mm (A B : Square V F) :
    D.mat (A*B) = D.mat A * B + A * D.mat B := by
  ext i j
  exact D.dot (A i) (fun k => B k j)

variable [DecidableEq V]

omit [Fintype V] in
@[simp] theorem mat_one : D.mat (1 : Square V F) = 0 := by
  ext i j; rw [mat_apply,Matrix.one_apply]; split <;> simp

omit [Fintype V] in
@[simp] theorem dJ (hub : V → V) (i : V) : D.mat (J F hub i) = 0 := by
  ext j k
  simp only [J,mat_apply,Matrix.sub_apply,vecMulVec_apply,delta,map_sub,prod,
    Matrix.zero_apply]
  split_ifs <;> simp

theorem pencil_deriv (hub : V → V) (z : V → F) (a : V)
    (hz : ∀ i, D.d (z i) = if i = a then 1 else 0) :
    D.mat (pencil hub z) = J F hub a := by
  have e : D.mat (pencil hub z) = ∑ i, D.mat (z i • J F hub i) := by
    ext i j
    simp [pencil,Matrix.sum_apply,map_sum]
  rw [e]
  simp [mat_smul,hz,ite_smul]

end Differential
end FastLDMI.Star
