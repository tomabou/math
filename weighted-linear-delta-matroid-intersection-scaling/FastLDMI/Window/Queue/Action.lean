import FastLDMI.Window.Queue.Paid

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable [Fintype V]

namespace Slot

def forward (a : Slot V K) : Matrix V V K :=
  1 + Matrix.of fun i j => if i = a.hub then a.row j else 0

def back (a : Slot V K) : Matrix V V K :=
  1 - Matrix.of fun i j => if i = a.hub then a.row j else 0

theorem right (a : Slot V K) (B : Matrix V V K) (i j : V) :
    (B * a.back) i j = B i j - B i a.hub * a.row j := by
  rw [back,Matrix.mul_sub,Matrix.mul_one]
  simp [Matrix.mul_apply,mul_ite]

theorem right_add (a : Slot V K) (B : Matrix V V K) (i j : V) :
    (B * a.forward) i j = B i j + B i a.hub * a.row j := by
  rw [forward,Matrix.mul_add,Matrix.mul_one]
  simp [Matrix.mul_apply,mul_ite]

theorem cancel (v : a.legal) : a.back * a.forward = 1 := by
  ext i j; rw [right_add]
  simp only [back,sub_apply,of_apply,v.2.1,ite_self,sub_zero,one_apply]
  by_cases t : i = a.hub <;> simp [t]

theorem unit (v : a.legal) : IsUnit a.forward.det := Matrix.isUnit_det_of_left_inverse (cancel v)

theorem inverse (v : a.legal) : a.forward⁻¹ = a.back := by
  rw [← Matrix.one_mul (a.forward⁻¹),← cancel v,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (unit v),Matrix.mul_one]

theorem right_effect (a : Slot V K) (B : Matrix V V K) :
    a.effect false B = B*a.back := by
  ext i j; rw [right]; simp [effect]

theorem both (a : Slot V K) (g : Alt B) :
    a.effect true B = a.backᵀ*B*a.back := by
  ext i j
  have l (i j : V) : (a.backᵀ * B) i j = B i j - B a.hub j * a.row i := by
    have e := right a Bᵀ j i
    rw [← Matrix.transpose_apply (Bᵀ * a.back), Matrix.transpose_mul, Matrix.transpose_transpose] at e
    exact e
  rw [right,l,l,g.diag,zero_mul,sub_zero,g.skew a.hub j]
  simp only [effect,of_apply,if_true]
  ring

omit [DecidableEq V] [Fintype V] in
theorem alt (a : Slot V K) (g : Alt B) : Alt (a.effect true B) := by
  constructor
  · intro i; simp [effect,g.diag]
  intro i j
  simp only [effect,of_apply,if_true]
  rw [g.skew i j]; ring

end Slot

end Queue

end
end FastLDMI.Gliding
