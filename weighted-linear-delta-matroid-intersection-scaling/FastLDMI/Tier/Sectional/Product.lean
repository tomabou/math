import FastLDMI.Tier.Sectional.Local

/-! # Principal rows and columns of products with a block-diagonal factor -/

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


theorem part_mul_right (b : Split C C Y) (X : Matrix I I K) :
    part C (X*Y) = part C X * part C Y := by
  ext i j
  by_cases t : C i
  · by_cases w : C j
    · rw [part_here t w]
      refine sum_congr rfl fun k _ => ?_
      dsimp only
      rw [part_right b w]
      by_cases u : C k
      · rw [part_here t u]
      rw [b.right u w,mul_zero,mul_zero]
    rw [part_off w]
    change _ = ∑ k, part C X i k * part C Y k j
    simp [part_off w Y,one_apply,part_off w X]
  rw [part_out t]
  change _ = ∑ k, part C X i k * part C Y k j
  simp [part_out t X,one_apply,part_out t Y]

theorem keep_same (u : C i) (v : C j) (X : Matrix I I K) :
    keep C X i j = X i j := if_pos ⟨u,v⟩

theorem part_any_slide (C : I → Prop) (X : Matrix I I K) :
    part (lift C) (slide X) = slide (keep C X) := by
  have r : Trial.EqualOn (lift C) (slide X) (slide (keep C X)) := by
    rintro (i|i) (j|j) a b <;> first | rfl | exact (keep_same (C:=C) (i:=i) (j:=j) a b X).symm
  have s : Trial.Supported C (keep C X) := by
    intro i j n
    by_contra t
    exact n (if_neg t)
  rw [part_eq r,confined_eq.mp (confined_slide s)]

theorem split_merge (C : I → Prop) (X Y : Matrix I I K) :
    Split C C (keep C X + keep (also C) Y) := by
  intro i j n
  by_cases u : keep C X i j = 0
  · have y : keep (also C) Y i j ≠ 0 := by
      rwa [Matrix.add_apply,u,zero_add] at n
    exact not_iff_not.mp (keep_split (also C) Y y)
  exact keep_split _ _ u

theorem part_merge (C : I → Prop) (X Y : Matrix I I K) :
    part (lift C) (slide (keep C X + keep (also C) Y)) = part (lift C) (slide X) := by
  rw [part_any_slide,part_any_slide]
  congr 1
  ext i j
  by_cases u : C i ∧ C j
  · rw [keep_same u.1 u.2,Matrix.add_apply,keep_away (C:=also C) (not_not.mpr u.1),add_zero]
  exact (if_neg u).trans (if_neg u).symm

theorem other_merge (C : I → Prop) (X Y : Matrix I I K) :
    part (lift (also C)) (slide (keep C X + keep (also C) Y)) =
      part (lift (also C)) (slide Y) := by
  have h : also (also C) = C := by ext; simp [also]
  simpa only [h,add_comm] using part_merge (also C) Y X

theorem Split.flip (z : Split (lift C) (lift C) F) :
    Split (lift (also C)) (lift (also C)) F := by
  rw [lift_other]; exact z.other


end
end FastLDMI.Tier.Sectional
