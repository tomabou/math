import BinaryRank

/-!
# Static work bounds for all three rank programs

Only the dimensions, fixed parameters and, for binary simulation, the
input word width occur here. No matrix, execution or correctness promise
is needed. In particular every branch of the generated syntax is covered.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
namespace Binary.Input

theorem work_le (r c n w H : ℕ) :
    (program r c n w H).work ≤ cost r c n H := by
  have mat : (matrix r c w H).work ≤ matrixCost r c H := by
    rw [matrix,Code.work,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (pad w H).work_le 1) 3) 2)
  have vec : (coeff r c n w H).work ≤ coeffCost r c n H := by
    rw [coeff,Code.work,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left mat 1) 1) 2)
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add_left mat 1)
    (Nat.add_le_add_left vec 1))

end Binary.Input

namespace Algorithm
variable {d : ℕ}

theorem field_work (s : Budget d) (L : ℕ) (K : Type) [Field K] (r c n : ℕ) :
    (fieldProgram s L K r c n).work ≤ costOverField s L r c n := by
  letI := trivialHeight K
  let g := gridSize s n
  let b := auxBudget s L r c n g
  let t := (certBuffers K r c n g (b+g)).lower (direct K (bufferCost r c n g (b+g)))
  let u := (certAnswer (F := Aux K) (r := r) (c := c) (n := n) (g := g) s L 0 g).lower
    (Scalar.backend K (b+g))
  exact Nat.add_le_add (t.work_le.trans_eq (Nat.mul_one _)) u.work_le

theorem direct_work (s : Budget d) (L : ℕ) (K : Type) [Field K] (r c n : ℕ) :
    (directProgram s L K r c n).work ≤ directCost s L r c n 0 := by
  letI := trivialHeight K
  let b := directCost s L r c n 0
  let t := (certDirect (F := K) (r := r) (c := c) (n := n) s L 0).lower (direct K b)
  exact t.work_le.trans_eq (Nat.mul_one _)

theorem binary_work (s : Budget d) (L r c n w : ℕ) :
    (binaryProgram s L r c n w).work ≤ binaryCost s L r c n w := by
  letI := trivialHeight (ZMod 2)
  let B := w + directCost s L r c n w
  let u := (certDirect (F := ℚ) (r := r) (c := c) (n := n) s L w).lower (Binary.backend B)
  exact Nat.add_le_add (Binary.Input.work_le r c n w B) u.work_le

end Algorithm
end BoundedRank
