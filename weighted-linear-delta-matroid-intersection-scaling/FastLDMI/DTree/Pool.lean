import FastLDMI.DTree.Potential

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Integer bookkeeping of the output and packet budget -/

def stipend (M A j : ℕ) := 30000000000*(A+1+M*(j+1))

def pool (M A j p e t : ℕ) :=
  potential A * stipend M A (j+p) + (A*t+e)*2000

theorem stipend_mono {M A A' j j' : ℕ} (a : A ≤ A') (b : j ≤ j') :
    stipend M A j ≤ stipend M A' j' := by unfold stipend; gcongr

theorem pool_mono {M A j p e t j' p' e' t' : ℕ}
    (u : j ≤ j') (v : p ≤ p') (w : e ≤ e') (q : t ≤ t') :
    pool M A j p e t ≤ pool M A j' p' e' t' := by
  unfold pool stipend
  gcongr

theorem pool_floor {M A j p e t : ℕ} (a : 0 < A) :
    200*(A+1) ≤ pool M A j p e t := by
  have u : 0 < potential A := by unfold potential; positivity
  have v := Nat.le_mul_of_pos_left (stipend M A (j+p)) u
  unfold pool
  unfold stipend at *
  omega

theorem pool_skip {M A j p e t : ℕ} (a : 0 < A) :
    pool M A j p e t + 100 ≤ pool M A j p e (t+1) := by
  unfold pool; rw [Nat.mul_succ A t]; omega

omit [DecidableEq I] in
theorem pool_split {M A j p e t : ℕ} {a f v y : I → ℕ}
    (h : ∑ i, a i = A) (s : ∑ i, f i = j)
    (u : ∑ i, v i = p) (q : ∑ i, y i = e) :
    ∑ i, pool M (a i) (f i) (v i) (y i) t ≤
      (∑ i, potential (a i)) * stipend M A (j+p) + (A*t+e)*2000 := by
  unfold pool
  rw [sum_add_distrib,←sum_mul,sum_add_distrib,q,←sum_mul,h,sum_mul]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro i d
  have av : a i ≤ A := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) d).trans h.le
  have fv : f i ≤ j := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) d).trans s.le
  have vv : v i ≤ p := (single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) d).trans u.le
  exact Nat.mul_le_mul_left _ (stipend_mono av (Nat.add_le_add fv vv))

theorem pool_up {M A j p e t b z y f x : ℕ}
    (g : z + b+1 ≤ potential A)
    (u : f ≤ z * stipend M A (j+p) + (A*t+e)*2000) (m : y ≤ p) :
    f + (b+1)*stipend M A (j+y) + 1000*x ≤ pool M A j p (e+x) (t+1) := by
  have q : z * stipend M A (j+p) + (b+1)*stipend M A (j+y) ≤
      potential A * stipend M A (j+p) := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ (stipend_mono le_rfl
      (Nat.add_le_add_left m _))) _).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold pool; rw [Nat.mul_succ A t]; omega

end
end FastLDMI.DTree
