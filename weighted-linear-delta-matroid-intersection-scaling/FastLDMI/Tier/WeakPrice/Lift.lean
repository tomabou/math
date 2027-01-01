import FastLDMI.Tier.WeakPrice.Read

/-! # A determinant-one shear injects the two arbitrary contact vectors -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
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

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}


def liftBy (G : Matrix V V K) := (1 : Matrix V V K) + Gᵀ

structure Lower (σ k : V → V) (h : V) (p q : V → ℤ) (G : Matrix V V K) : Prop where
  rows : Rows σ G
  fiber : ∀ ⦃i j⦄, G i j ≠ 0 → k j = k h
  price : ∀ ⦃i j⦄, G i j ≠ 0 → q j ≤ p i

theorem lift_unit (v : Rows σ G) : IsUnit (liftBy G).det := by
  have z : G*G = 0 := by
    ext i j
    apply sum_eq_zero
    intro k _
    by_contra d
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp d
    exact (v a).2 (v b).1
  have y : liftBy G * (1-Gᵀ) = 1 := by
    rw [liftBy,Matrix.add_mul,Matrix.mul_sub (Gᵀ),Matrix.one_mul,Matrix.mul_one,
      ←transpose_mul,z,transpose_zero,sub_zero,sub_add_cancel]
  have h := congrArg Matrix.det y
  rw [det_mul,det_one] at h
  exact IsUnit.of_mul_eq_one _ h

namespace Lower
variable (v : Lower σ k h p q G)
include v

theorem loc : Aligned (seats σ k (k h)) (liftBy G) := by
  intro i j n
  by_cases d : i = j
  · rw [d]
  rw [liftBy,Matrix.add_apply,one_apply,if_neg d,zero_add,transpose_apply] at n
  rw [seats,if_neg (v.rows n).2,seats,if_pos (v.rows n).1,v.fiber n]

theorem filter : Respects (setPrice σ q p) (setPrice σ q p) (liftBy G) := by
  intro i j n
  by_cases d : i = j
  · rw [d]
  rw [liftBy,Matrix.add_apply,one_apply,if_neg d,zero_add,transpose_apply] at n
  rw [setPrice,if_neg (v.rows n).2,setPrice,if_pos (v.rows n).1]
  exact v.price n

theorem zero (b : Between k X) : G * X * Gᵀ = 0 := by
  ext i j
  apply sum_eq_zero
  intro l _
  by_cases a : G j l = 0
  · simp [a]
  have e : (G*X) i l = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun t _ => ?_
    by_cases u : G i t = 0
    · rw [u,zero_mul]
    rw [b t l ((v.fiber u).trans (v.fiber a).symm),mul_zero]
  dsimp only
  rw [e,zero_mul]

theorem shear (a : Alt X) (b : Between k X) :
    (liftBy G)ᵀ * X * liftBy G = splice (G*X) + X := by
  have e : Xᵀ = -X := Matrix.ext fun i j => a.skew j i
  rw [liftBy,transpose_add,transpose_one,transpose_transpose,Matrix.add_mul,Matrix.one_mul,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_one,Matrix.mul_one,v.zero b,
      add_zero,splice,transpose_mul,e,Matrix.neg_mul,sub_neg_eq_add]
  abel

theorem new_rows (v₀ : Blank σ X) (b : Alt X) : Rows σ (G*X) := by
  intro i j n
  rw [Matrix.mul_apply] at n
  obtain ⟨l,_,z⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨s,t⟩ := mul_ne_zero_iff.mp z
  exact ⟨(v.rows s).1,fun d => t (v₀.zero b d _)⟩

theorem lift_live (s : Clean σ k) (e : σ i = i)
    (y : Live (seats σ k i) L J (setPrice σ q p) w) :
    Live (seats σ k (k h)) (Polar.basis (liftBy G) * L) J (setPrice σ q p) w :=
  (y.merge (attach_merge s e h)).change (lift_unit v.rows) v.loc v.filter

end Lower

end
end FastLDMI.Tier.WeakPrice
