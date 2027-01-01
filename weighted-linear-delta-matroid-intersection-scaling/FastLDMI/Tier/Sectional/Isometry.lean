import FastLDMI.Tier.Sectional.Restrict
import FastLDMI.Tier.Sectional.Score

/-! # Quadratic form and filtration on independent components -/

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


theorem energy_parts (C : I → Prop) (x : H I → K) :
    energy x = energy (vector (lift C) x) + energy (vector (lift (also C)) x) := by
  classical
  unfold energy dotProduct
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : C i <;> simp [Function.comp,vector,also,h]

theorem crop_vector (z : Split (lift C) (lift C) F) (x : H I → K) :
    vector (lift C) (part (lift C) F *ᵥ x) = F *ᵥ vector (lift C) x := by
  rw [z.mv]
  ext i
  by_cases h : lift C i
  · rw [vector_here h,vector_here h,z.part_mv _ h]
  rw [vector_away h,vector_away h]

theorem off_vector (C : I → Prop) (F : Polar.Change I K) (x : H I → K) :
    vector (lift (also C)) (part (lift C) F *ᵥ x) = vector (lift (also C)) x := by
  rw [lift_other]
  ext i
  by_cases h : also (lift C) i
  · rw [vector_here h,vector_here h,part_mv_out (show ¬lift C i from h)]
  rw [vector_away h,vector_away h]

theorem Split.iso (z : Split (lift C) (lift C) F) (a : Iso F) :
    Iso (part (lift C) F) := by
  refine ⟨z.unit a.unit,fun x => ?_⟩
  rw [energy_parts C,crop_vector z,off_vector,a.energy,← energy_parts]

theorem price_eq {q r : I → ℤ} (v : ∀ i, C i → q i = r i)
    {i : H I} (h : lift C i) : price q i = price r i := by
  cases i with
  | inl i => exact v i h
  | inr i => exact congrArg Neg.neg (v i h)

theorem Split.respects {q r q' r' : I → ℤ} (z : Split (lift C) (lift C) F)
    (y : Respects (price q) (price r) F)
    (u : ∀ i, C i → q' i = q i) (v : ∀ i, C i → r' i = r i)
    (w : ∀ i, ¬C i → q' i = r' i) :
    Respects (price q') (price r') (part (lift C) F) := by
  intro i j n
  by_cases h : lift C i
  · rw [part_left z h] at n
    rw [price_eq u h,price_eq v ((z n).mp h)]
    exact y n
  rw [part_out h] at n
  have t : i = j := by
    by_contra d
    exact n (by simp [one_apply,d])
  subst j
  exact (price_eq (C:=also C) w (by rw [lift_other]; exact h)).le

theorem Split.join {q r : I → ℤ} (z : Split (lift C) (lift C) F)
    (y : Respects (price q) (price r) (part (lift C) F))
    (w : Respects (price q) (price r) (part (lift (also C)) F)) :
    Respects (price q) (price r) F := by
  intro i j n
  by_cases h : lift C i
  · apply y; rw [part_left z h]; exact n
  apply w; rw [lift_other,part_left z.other (show also (lift C) i from h)]; exact n


end
end FastLDMI.Tier.Sectional
