import NR15.Shear.Bill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem room (d : Ready x n c p) (q : 0 ≤ δ) :
    Room δ x n c p (price δ (size x) (cols x) (limit x) n c p) := by
  have first : size x + 2 ≤ size x + limit x + 2 := by omega
  have pre (u : ℕ) (w : u ≤ limit x + logFactor (size x) + 2 + cols x * (c+5)) :
      ((size x+1:ℕ):ℝ) * (u:ℝ) ≤ (units x n c p:ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul ((Nat.le_succ _).trans first) w).trans
      (Nat.le_add_right _ _))
  have g := pricing d q
  have r : 1 ≤ ((limit x*limit x:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos d.pos d.pos)) q
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [area,Nat.cast_mul]; exact (pre _ (by have := d.inner; omega)).trans g
  · rw [Merge.price,← Nat.cast_add_one, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Nat.mul_le_mul first (by omega)).trans
      (Nat.le_add_right _ _))).trans g
  · exact (Nat.cast_le.mpr (bound_pivots d)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) r)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound_blocks d)) (by positivity)
  · rw [area,Nat.cast_mul]
    have a := Nat.le_mul_of_pos_right (cols x) (show 0 < c+5 by omega)
    exact (pre _ (by omega)).trans g

theorem paid (q : 0 < δ) (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Ready (z i) (n i) (c i) (p i)) :
    Paid F z (fun i => out (z i))
      (fun i => price δ (size (z i)) (cols (z i)) (limit (z i)) (n i) (c i) (p i)) :=
  paid_out q z n c p d fun i => room (d i) q.le


end NR15.Shear
