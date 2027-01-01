import FastLDMI.Tier.Sectional.Block

/-! # Changing and restricting a basis commute -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I]

theorem Split.inverse (z : Split C C X) : Split C C X⁻¹ := by
  classical
  by_cases b : IsUnit X.det
  · have h (v : I → K) : X⁻¹ *ᵥ vector C v = vector C (X⁻¹ *ᵥ v) := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr (X.isUnit_iff_isUnit_det.mpr b)
      rw [mulVec_mulVec,z.mv,mulVec_mulVec,mul_nonsing_inv _ b,one_mulVec,one_mulVec]
    intro i j g
    have eq := congrFun (h (Pi.single j 1)) i
    have g₁ (u : C j) : vector C (Pi.single j (1 : K)) = Pi.single j 1 := by
      ext l
      by_cases p : l = j
      · subst l; rw [vector_here u]
      simp [vector,p]
    have g₂ (u : ¬C j) : vector C (Pi.single j (1 : K)) = 0 := by
      ext l
      by_cases p : l = j
      · subst l; rw [vector_away u]; rfl
      simp [vector,p]
    constructor
    · intro t
      by_contra y
      rw [g₂ y,vector_here t,mulVec_zero] at eq
      exact g (by simpa using eq.symm)
    intro t
    by_contra y
    rw [g₁ t,vector_away y] at eq
    exact g (by simpa using eq)
  rw [nonsing_inv_apply_not_isUnit _ b]
  intro i j p
  exact (p rfl).elim

theorem Split.part_pair (z : Split C C X) (u : IsUnit X.det) :
    part C X * part C X⁻¹ = 1 := by
  rw [← part_mul z z.inverse,mul_nonsing_inv _ u,part_one]

theorem Split.unit (z : Split C C X) (u : IsUnit X.det) :
    IsUnit (part C X).det := by
  have p : IsUnit (part C X * part C X⁻¹).det := by rw [z.part_pair u]; simp
  rw [det_mul] at p
  exact isUnit_of_mul_isUnit_left p

theorem Split.part_inverse (z : Split C C X) (u : IsUnit X.det) :
    (part C X)⁻¹ = part C X⁻¹ := by
  conv =>
    lhs
    rw [← Matrix.mul_one (part C X)⁻¹,← z.part_pair u,← Matrix.mul_assoc,
      nonsing_inv_mul _ (z.unit u),Matrix.one_mul]

theorem Split.compare (z : Split C C X) (u : IsUnit X.det)
    {x : I → K} (v : ∀ i, ¬ C i → x i = 0) :
    x ᵥ* (part C X)⁻¹ = x ᵥ* X⁻¹ := by
  rw [z.part_inverse u]
  ext j
  refine sum_congr rfl fun i _ => ?_
  by_cases t : C i
  · dsimp only; rw [part_left z.inverse t]
  rw [v _ t,zero_mul,zero_mul]

theorem Split.part_mv (z : Split C C X) (x : I → K) (b : C i) :
    (part C X *ᵥ x) i = (X *ᵥ x) i :=
  sum_congr rfl fun _ _ => congrArg (· * _) (part_left z b _)

theorem part_mv_out (b : ¬C i) (x : I → K) (X : Matrix I I K) :
    (part C X *ᵥ x) i = x i := by
  have k : (part C X *ᵥ x) i = ((1 : Matrix I I K) *ᵥ x) i :=
    sum_congr rfl fun _ _ => congrArg (· * _) (part_out b X _)
  rw [k,one_mulVec]

end
end FastLDMI.Tier.Sectional
