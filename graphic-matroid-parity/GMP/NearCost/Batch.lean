import GMP.NearCost.Price

/-!
# One side of the near search
-/

namespace GMP.NearCost

open GMP.Panels GMP.Near

variable {n m k q c A j r : ℕ} (sh : Budget.Shape n m k)

private theorem reorder (a x y : ℕ) : a*x*(2*y) = 2*a*(y*x) := by ring

private theorem reorder' (c a x m w : ℕ) : c*(a*x*(m*w)) = c*a*(m*(w*x)) := by ring

include sh

theorem fee (x : Engine.Batch q) (n_eq : x.n = n) (level : x.level = 2*k+1)
    (A : ℕ) (small : r ≤ j) :
    x.fee (x.allowance A r) ≤ 2*A*unit n k j := by
  rw [Engine.Batch.fee,x.eq,n_eq,level,Near.width,unit]
  have hw : Time.width n + 1 ≤ 2*Time.width n := by
    have := Time.width_pos sh.vertices
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left A (mono n k small)) hw).trans_eq (reorder _ _ _)

theorem expense (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ))
    (x : Engine.Batch q) (n_eq : x.n = n) (level : x.level = 2*k+1)
    (sizes : Scale.Size x.s x.r m x.level c) (cpos : 1 ≤ c)
    (apos : 0 < A) (small : r ≤ j) :
    x.expense (x.allowance A r) (Capped.cap n k+1) 0 ≤
      Engine.coefficient c*A*(m*unit n k j) := by
  have room : Capped.cap n k+1 ≤ c*x.b := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ cpos)
    rw [Engine.Batch.b,n_eq,level,size sh lo]
    omega
  refine (Engine.total sizes (x.positive apos r) room (Nat.zero_le _)).trans ?_
  rw [x.eq,n_eq,level,unit]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A
    (mono n k small)))).trans_eq (reorder' _ _ _ _ _)

end GMP.NearCost
