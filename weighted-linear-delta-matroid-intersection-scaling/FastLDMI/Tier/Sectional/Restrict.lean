import FastLDMI.Tier.Sectional.Vector

/-! # Restriction identities for the elementary coordinate changes -/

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

def keep (C : I → Prop) (X : Matrix I I K) : Matrix I I K := by
  classical
  exact Matrix.of fun i j => if C i ∧ C j then X i j else 0

theorem keep_split (C : I → Prop) (X : Matrix I I K) : Split C C (keep C X) := by
  classical
  intro i j n
  by_cases t : C i ∧ C j
  · exact iff_of_true t.1 t.2
  exact (n (if_neg t)).elim

theorem keep_alt (C : I → Prop) (a : Alt X) : Alt (keep C X) := by
  classical
  constructor
  · simp [keep,a.diag]
  intro i j
  by_cases h : C i ∧ C j
  · simp [keep,h.1,h.2,a.skew i j]
  simp [keep,h,mt And.symm h]

theorem keep_here (a : Split C C X) (u : C i) (j : I) :
    keep C X i j = X i j := by
  classical
  by_cases w : C j
  · exact if_pos ⟨u,w⟩
  exact ((keep_split C X).left u w).trans (a.left u w).symm

theorem keep_away (u : ¬C i) (X : Matrix I I K) (j : I) :
    keep C X i j = 0 := by
  classical
  exact if_neg fun h => u h.1

theorem keep_mv (a : Split C C X) (x : I → K) (u : C i) :
    (keep C X *ᵥ x) i = (X *ᵥ x) i :=
  sum_congr rfl fun _ _ => congrArg (· * _) (keep_here a u _)

theorem keep_zero (x : I → K) (u : ¬C i) : (keep C X *ᵥ x) i = 0 := by
  apply sum_eq_zero
  intro j _
  dsimp only
  rw [keep_away u,zero_mul]

theorem part_transpose (C : I → Prop) (X : Matrix I I K) :
    part C Xᵀ = (part C X)ᵀ := by
  classical
  ext i j
  simp [part,one_apply,and_comm,eq_comm]

theorem part_slide (z : Split C C X) :
    part (lift C) (slide X) = slide (keep C X) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  ext i
  by_cases t : lift C i
  · rw [(split_slide z).part_mv _ t,slide_mv,slide_mv]
    cases i with
    | inl _ => rfl
    | inr i =>
      simp only [Sum.elim_inr,Pi.add_apply,keep_mv z _ (show C i from t)]
  rw [part_mv_out t,slide_mv]
  cases i with
  | inl _ => rfl
  | inr i =>
    simp only [Sum.elim_inr,Pi.add_apply,keep_zero _ (show ¬ C i from t),zero_add]
    rfl

theorem part_basis (z : Split C C X) (u : IsUnit X.det) :
    part (lift C) (basis X) = basis (part C X) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have w : ((part C X)⁻¹)ᵀ = part C (X⁻¹)ᵀ := by
    rw [z.part_inverse u,part_transpose]
  ext i
  by_cases t : lift C i
  · rw [(split_basis z).part_mv _ t,basis_mv,basis_mv,w]
    cases i with
    | inl i => exact (z.part_mv _ (show C i from t)).symm
    | inr i => exact (z.inverse.symm.part_mv _ (show C i from t)).symm
  rw [part_mv_out t,basis_mv,w]
  cases i with
  | inl i => exact (part_mv_out (show ¬C i from t) (pos (Pi.single j 1)) X).symm
  | inr i => exact (part_mv_out (show ¬C i from t) (mom (Pi.single j 1)) (X⁻¹)ᵀ).symm

theorem within_empty (C : I → Prop) : within C ∅ = ∅ := by
  ext; simp

theorem within_inside (C : I → Prop) (U : Finset I) (h : ∀ j ∈ U, C j) :
    within C U = U := by ext i; simp; exact h i

theorem within_away (C : I → Prop) (U : Finset I) (h : ∀ j ∈ U, ¬C j) :
    within C U = ∅ := by ext i; simp; exact h i

theorem part_within (C : I → Prop) (X : Matrix I I K) :
    part C (part C X) = part C X := by
  apply part_eq
  exact fun _ _ a b => part_here a b _

theorem part_away (C : I → Prop) (X : Matrix I I K) :
    part (also C) (part C X) = 1 := by
  rw [← part_one (also C)]
  exact part_eq fun _ _ a _ => part_out a _ _

end
end FastLDMI.Tier.Sectional
