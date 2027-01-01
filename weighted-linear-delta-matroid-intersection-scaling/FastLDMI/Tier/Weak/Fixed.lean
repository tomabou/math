import FastLDMI.Tier.Weak.Attach

/-! # Keeping all synthetic points fixed through the matrix action -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


structure Stationary (σ : V → V) (A : Matrix V V K) : Prop where
  row : ∀ i, σ i = i → ∀ j, A i j = (1:Matrix V V K) i j
  col : ∀ i, σ i = i → ∀ j, A j i = (1:Matrix V V K) j i

theorem Travel.fixed (v : Travel P x y L M g t p b A) : Stationary P.mate A :=
  ⟨fun i h => v.row _ (.inl h),fun i h => v.col _ (.inl h)⟩

namespace Stationary
variable (v : Stationary σ A)
include v

theorem inverse (u : IsUnit A.det) : Stationary σ A⁻¹ := by
  constructor
  · intro i h j
    have t : (A*A⁻¹) i j = A⁻¹ i j := by
      simp [Matrix.mul_apply,v.row _ h,one_apply]
    rw [mul_nonsing_inv _ u] at t; exact t.symm
  intro i h j
  have t : (A⁻¹*A) j i = A⁻¹ j i := by
    simp [Matrix.mul_apply,v.col _ h,one_apply]
  rw [nonsing_inv_mul _ u] at t; exact t.symm

theorem tags : Aligned (tag σ) A := by
  intro i j t
  by_cases e : i = j
  · rw [e]
  have a : σ i ≠ i := fun u => t (by rw [v.row _ u,one_apply,if_neg e])
  have d : σ j ≠ j := fun u => t (by rw [v.col _ u,one_apply,if_neg e])
  rw [tag,tag,if_neg a,if_neg d]

theorem preserve (d : Rows σ F) : Rows σ (F*A) := by
  intro i j t
  rw [Matrix.mul_apply] at t
  obtain ⟨k,_,u⟩ := exists_ne_zero_of_sum_ne_zero t
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp u
  have w := d a
  refine ⟨w.1,fun e => ?_⟩
  have t : k ≠ j := fun h => w.2 (h ▸ e)
  exact b (by rw [v.col _ e,one_apply,if_neg t])

theorem identity (d : Rows σ F) : Aᵀ * F = F := by
  ext i j
  rw [Matrix.mul_apply]
  refine sum_eq_single i ?_ ?_ |>.trans ?_
  · intro k _ e
    by_cases h : F k j = 0
    · rw [h,mul_zero]
    rw [transpose_apply,v.row _ (d h).1,one_apply,if_neg e,zero_mul]
  · exact fun u => (u (mem_univ _)).elim
  by_cases h : F i j = 0
  · rw [h,mul_zero]
  rw [transpose_apply,v.row _ (d h).1,one_apply,if_pos rfl,one_mul]

theorem splice_act (d : Rows σ F) : Aᵀ * splice F * A = splice (F*A) := by
  have t : Fᵀ * A = Fᵀ := by
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose (v.identity d)
  rw [splice,Matrix.mul_sub,v.identity d,Matrix.sub_mul,Matrix.mul_assoc,t,splice,transpose_mul]

end Stationary

end
end FastLDMI.Tier.Weak
