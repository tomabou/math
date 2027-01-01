import FastLDMI.Crossing.Contact

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

open Harvest Polar
variable (w : Path P U s) {A : Finset (Fin k)}

theorem restore (p : Alt P.mat) (n : ℕ) :
    (shift w n)ᵀ * (transformed w n * shift w n) = transformed w 0 := by
  have u : IsUnit (w.L n).det := (w.valid n).unit p
  have e : (w.L n)⁻¹ * shift w n = (w.L 0)⁻¹ := by
    rw [shift,← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul]
  rw [transformed,Table.inBasis,Matrix.mul_assoc,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← transpose_mul,e]
  rfl

theorem assign (e : term w n i j x y ≠ 0) (m : atTime w x y = n) :
    atTime w i j = n := by
  have b := block w n.val (Nat.le_of_lt_succ n.isLt)
  exact agree_meet w m (b (left_ne_zero_of_mul e))
    (b (right_ne_zero_of_mul (right_ne_zero_of_mul e)))

theorem sum_terms (p : Alt P.mat) (i j : V) :
    (∑ n : Fin (k+1), ∑ x : V, ∑ y : V,
      if atTime w x y = n then term w n i j x y else 0) =
    transformed w 0 i j := by
  rw [sum_eq_single (atTime w i j)]
  · conv_rhs => rw [← restore w p (atTime w i j).val]
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro x _
    rw [transpose_apply,Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro y _
    split
    · rfl
    rename_i d
    symm
    by_contra z
    have b := block w (atTime w i j).val (Nat.le_of_lt_succ (atTime w i j).isLt)
    exact d (agree_meet w rfl (b (left_ne_zero_of_mul z)).symm
      (b (right_ne_zero_of_mul (right_ne_zero_of_mul z))).symm)
  · intro n _ d
    exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
      split
      next m =>
        by_contra z; exact d (assign w z m).symm
      rfl
  · simp

open scoped Classical
theorem slice (A : Finset (Fin k)) (i j : V) (n : Fin (k+1)) (x : V) :
    (∑ y, contribution w A i j (site n x) y) =
    ∑ y : V, if linked s A (inr i) (inr j) ∧ atTime w x y = n then term w n i j x y else 0 := by
  rw [high_sum,sum_eq_single n]
  · simp only [local_sum]
  · intro t _ d
    simp [contribution,cutC,on_stage,Ne.symm d]
  · simp

theorem pull_mask (p : Alt P.mat) (A : Finset (Fin k)) :
    pull (maskedC s A (C w)) (coord w A) =
      Pf.masked (transformed w 0) (A.image fun a => (s a).scope) := by
  funext i j
  have z : pull (maskedC s A (C w)) (coord w A) i j =
      ∑ x, ∑ y, contribution w A i j x y := by
    simp only [pull,mv,contribution,mul_sum]
  rw [z,high_sum]
  simp only [slice,Pf.masked,← eq_link (s := s) (A := A)]
  by_cases e : linked s A (inr i) (inr j)
  · simp only [e,true_and,if_true]; exact sum_terms w p i j
  simp [e]

def slab := matrix (C w) (source s)

theorem alt_slab (p : Alt P.mat) : Alt (slab w) := Cone.alt (C_alt w p) _

theorem masked_reg (p : Alt P.mat) (A : Finset (Fin k)) (Z : Finset V) :
    Reg (Pf.masked (slab w) (A.image (side s))) (chosen Z) ↔
      Reg (Pf.masked (transformed w 0) (A.image fun a => (s a).scope)) Z := by
  have b : Alt (maskedC s A (C w)) := Pf.mask_alt (C_alt w p) _
  rw [slab,masked_equation,Cone.regular b (lifted w p A),
    pull_mask w p]

theorem reg (p : Alt P.mat) (Z : Finset V) :
    Reg (slab w) (chosen Z) ↔ Reg (transformed w 0) Z :=
  by simpa using masked_reg w p ∅ Z

end
end FastLDMI.Crossing
