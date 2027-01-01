import FastLDMI.Tier.Sectional.Submatrix

/-! # Local indexing of elementary factors -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r q' r' p s : I → ℤ} {l : ℤ}

variable [Fintype J] {e : J → I} {j₀ k₀ : J}


def pull (e : J → I) (D : Finset I) : Finset J :=
  univ.filter fun i => e i ∈ D

@[simp] theorem mem_pull (e : J → I) (D : Finset I) (i : J) :
    i ∈ pull e D ↔ e i ∈ D := by simp [pull]

theorem sub_turn (s : Span C e) (D : Finset I) :
    block e (turn K D) = turn K (pull e D) := by
  have b := span_lift s
  have h (i : H J) : changeAt D (both e i) = both e (changeAt (pull e D) i) := by
    rcases i with i|i <;> by_cases t : e i ∈ D <;> simp [changeAt,both,t]
  ext i j
  change (1 : Polar.Change I K) (changeAt D (both e i)) (both e j) =
    (1 : Polar.Change J K) (changeAt (pull e D) i) j
  simp [h,one_apply,b.inj.eq_iff]

theorem sub_slide (s : Span C e) (X : Matrix I I K) :
    block e (slide X) = slide (X.submatrix e e) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> first
    | rfl
    | exact congrFun (congrFun (restrict_one (K:=K) s) i) j

theorem sub_inverse (s : Span C e) (z : Split C C X) (w : IsUnit X.det) :
    (X⁻¹).submatrix e e = (X.submatrix e e)⁻¹ := by
  calc
    _ = (X.submatrix e e)⁻¹ * (X.submatrix e e * (X⁻¹).submatrix e e) := by
      rw [←Matrix.mul_assoc,nonsing_inv_mul _ (restrict_unit s z w),Matrix.one_mul]
    _ = _ := by rw [←restrict_mul s z,mul_nonsing_inv _ w,restrict_one s,Matrix.mul_one]

theorem sub_basis (s : Span C e) (z : Split C C X) (w : IsUnit X.det) :
    block e (basis X) = basis (X.submatrix e e) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> first
    | rfl
    | exact congrFun (congrFun (sub_inverse s z w) j) i

theorem sub_fan (s : Span C e) (b : e j₀ = i) (f : I → K) :
    (fan i f).submatrix e e = fan j₀ (f ∘ e) := by
  ext j k
  by_cases u : j = j₀
  · subst j; rw [submatrix_apply,b,fan,fan,updateRow_self,updateRow_self]; rfl
  have n : e j ≠ i := by rw [← b]; exact fun t => u (s.inj t)
  rw [submatrix_apply,fan,fan,updateRow_ne u,updateRow_ne n]
  exact congrFun (congrFun (restrict_one (K:=K) s) j) k

theorem sub_fuse (s : Span C e) {f : I → K} (b : e j₀ = i)
    (z : Split C C (fan i f)) (a : f i = 1) (Y : Matrix I I K) :
    block e (fuse i f Y) = fuse j₀ (f ∘ e) (Y.submatrix e e) := by
  rw [fuse,block_mul s (split_basis z),sub_basis s z (fan_unit a),sub_fan s b,
      sub_slide s,fuse]


end
end FastLDMI.Tier.Sectional
