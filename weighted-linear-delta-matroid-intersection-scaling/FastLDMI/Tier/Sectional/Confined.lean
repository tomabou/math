import FastLDMI.Tier.Sectional.Isometry

/-! # Algebra for coordinate changes that are identity off a component -/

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


open Trial

theorem confined_eq : Confined C X ↔ part C X = X := by
  classical
  constructor
  · intro h
    ext i j
    by_cases p : C i ∧ C j
    · exact part_here p.1 p.2 _
    exact (if_neg p).trans (not_not.mp (mt (h _ _) p)).symm
  intro h i j u
  by_contra t
  exact u (by rw [← h]; exact if_neg t)

theorem confined_split (h : Confined C X) : Split C C X := by
  rw [← confined_eq.mp h]
  exact part_split ..

theorem supported_split (h : Supported C X) : Split C C X :=
  fun i j n => iff_of_true (h i j n).1 (h i j n).2

theorem supported_eq (h : Supported C X) : keep C X = X := by
  classical
  ext i j
  by_cases p : C i ∧ C j
  · exact if_pos p
  exact (if_neg p).trans (not_not.mp (mt (h _ _) p)).symm

theorem confined_one (C : I → Prop) : Confined C (1 : Matrix I I K) :=
  confined_eq.mpr (part_one C)

theorem confined_mul (h : Confined C X) (g : Confined C Y) : Confined C (X * Y) := by
  apply confined_eq.mpr
  rw [part_mul (confined_split h) (confined_split g),confined_eq.mp h,confined_eq.mp g]

theorem confined_inv (h : Confined C X) (g : IsUnit X.det) : Confined C X⁻¹ := by
  apply confined_eq.mpr
  rw [← (confined_split h).part_inverse g,confined_eq.mp h]

theorem confined_basis (h : Confined C X) (g : IsUnit X.det) : Confined (lift C) (basis X) := by
  apply confined_eq.mpr
  rw [part_basis (confined_split h) g,confined_eq.mp h]

theorem confined_slide (h : Supported C X) : Confined (lift C) (slide X) := by
  apply confined_eq.mpr
  rw [part_slide (supported_split h),supported_eq h]

theorem confined_turn (h : ∀ i ∈ U, C i) : Confined (lift C) (turn K U) := by
  apply confined_eq.mpr
  rw [part_turn,within_fixed h]

theorem confined_away (h : Confined C X) (e : Trial.Separate P C) : part P X = 1 := by
  rw [← part_one P]
  exact part_eq fun _ _ _ y => h.column (e _ y) _

theorem confined_other (h : Confined C X) : part (also C) X = 1 :=
  confined_away h fun _ y => y

theorem confined_apply {C P : I → Prop} (h : Confined C X)
    (e : (∀ i, C i → P i) ∨ (∀ i, C i → ¬P i)) : Split P P X := by
  rcases e with v|v
  · exact confined_split (h.widen v)
  have k := (confined_split (h.widen (D:=also P) v)).other
  have y : also (also P) = P := by ext; simp [also]
  rwa [y] at k


end
end FastLDMI.Tier.Sectional
