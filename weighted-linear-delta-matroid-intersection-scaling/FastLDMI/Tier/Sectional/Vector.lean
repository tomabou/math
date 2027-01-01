import FastLDMI.Tier.Sectional.Inverse

/-! # Scalar and hyperbolic coordinate masks -/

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

def lift (C : I → Prop) : H I → Prop := Sum.elim C C

def within (C : I → Prop) (U : Finset I) : Finset I := by
  classical
  exact U.filter C

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_within (C : I → Prop) (U : Finset I) (i : I) :
    i ∈ within C U ↔ i ∈ U ∧ C i := by
  classical
  exact mem_filter

@[simp] theorem lift_inl (C : I → Prop) (i : I) : lift C (inl i) = C i := rfl
@[simp] theorem lift_inr (C : I → Prop) (i : I) : lift C (inr i) = C i := rfl

theorem lift_other (C : I → Prop) : lift (also C) = also (lift C) := by
  funext j; cases j <;> rfl

theorem pos_cut (C : I → Prop) (x : H I → K) :
    pos (vector (lift C) x) = vector C (pos x) := rfl

theorem mom_cut (C : I → Prop) (x : H I → K) :
    mom (vector (lift C) x) = vector C (mom x) := rfl

theorem split_of_mv [Fintype J]
    (h : ∀ x : J → K, A *ᵥ vector D x = vector C (A *ᵥ x)) : Split C D A := by
  classical
  intro i j g
  have eq := congrFun (h (Pi.single j 1)) i
  have g₁ (u : D j) : vector D (Pi.single j (1 : K)) = Pi.single j 1 := by
    ext l
    by_cases p : l = j
    · subst l; rw [vector_here u]
    simp [vector,p]
  have g₂ (u : ¬D j) : vector D (Pi.single j (1 : K)) = 0 := by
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

theorem split_turn (C : I → Prop) (U : Finset I) :
    Split (lift C) (lift C) (turn K U) := by
  intro i j n
  have eq : changeAt U i = j := by
    by_contra b
    exact n (by simp [turn,one_apply,b])
  subst j
  rcases i with a | a <;> by_cases t : a ∈ U <;> simp [changeAt,t]

theorem part_turn (C : I → Prop) (U : Finset I) :
    part (lift C) (turn K U) = turn K (within C U) := by
  ext i j
  by_cases h : lift C i
  · rw [part_left (split_turn C U) h j]
    have w : changeAt (within C U) i = changeAt U i := by
      rcases i with a | a <;> have z : C a := h
      all_goals by_cases e : a ∈ U <;> simp [changeAt,z,e]
    exact congrArg (fun z => (1 : Polar.Change I K) z j) w.symm
  rw [part_out h]
  have w : changeAt (within C U) i = i := by
    rcases i with a | a <;> have z : ¬C a := h
    all_goals simp [changeAt,z]
  exact congrArg (fun z => (1 : Polar.Change I K) z j) w.symm

theorem vector_zero (C : I → Prop) : vector C (0 : I → K) = 0 := by
  ext; simp [vector]

theorem vector_add (C : I → Prop) (x y : I → K) :
    vector C (x+y) = vector C x + vector C y := by
  ext i
  by_cases t : C i <;> simp [vector,t]

theorem split_basis (z : Split C C X) : Split (lift C) (lift C) (basis X) := by
  apply split_of_mv
  intro x
  apply pos_mom
  · rw [pos_cut,basis_mv,basis_mv]
    exact z.mv _
  · rw [mom_cut,basis_mv,basis_mv]
    exact z.inverse.symm.mv _

theorem split_slide (z : Split C C X) : Split (lift C) (lift C) (slide X) := by
  apply split_of_mv
  intro x
  apply pos_mom
  · rw [pos_cut,slide_mv,slide_mv]
    exact pos_cut _ _
  · rw [mom_cut,slide_mv,slide_mv]
    change X *ᵥ pos (vector (lift C) x) + mom (vector (lift C) x) =
      vector C (X *ᵥ pos x + mom x)
    rw [vector_add,pos_cut,mom_cut,z.mv]

end
end FastLDMI.Tier.Sectional
