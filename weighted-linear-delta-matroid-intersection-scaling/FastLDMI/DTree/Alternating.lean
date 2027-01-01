import FastLDMI.DTree.Flow

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Alternation of the compressed table and exact inverse columns -/

omit [DecidableEq T] [Fintype T] [DecidableEq V] [Fintype V] in
theorem block_alt (e : Alt E) (b : Alt B) (F : Matrix T V K) :
    Alt (fromBlocks E F (-Fᵀ) B) := by
  constructor
  · rintro (i|i)
    · exact e.diag _
    · exact b.diag _
  rintro (i|i) (j|j)
  · exact e.skew _ _
  · simp
  · rfl
  exact b.skew _ _

omit [DecidableEq T] [Fintype T] [DecidableEq V] [Fintype V] in
theorem border_alt (e : Alt E) (b : Alt B) (F : Matrix T V K) :
    Alt (border E F B) :=
  block_alt e ⟨fun i => by simp [b.diag],fun i j => by simp [b.skew i j]⟩ F

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem hinge_alt (a : Heads g) (v : Signals g K) : Alt (hinge a v) := by
  constructor
  · rintro (i|i) <;> rfl
  rintro (i|i) (j|j) <;> by_cases h : i = j <;> simp [hinge,h,Ne.symm]

omit [DecidableEq T] [Fintype T] in
theorem table_alt (a : Heads g) (v : Signals g K)
    (e : Alt E) (b : Alt B) (F : Matrix T V K) : Alt (table a v E F B) := by
  apply block_alt e _ _
  apply Star.alt_of_quad
  intro z
  rw [sub_mulVec,neg_mulVec,dotProduct_sub,dotProduct_neg,
    Star.alternating (hinge_alt a v),← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose,Star.alternating b,neg_zero,sub_zero]

theorem inv_alt (b : Alt B) (u : IsUnit B.det) : Alt (B⁻¹ : Matrix V V K) := by
  apply Star.alt_of_quad
  intro z
  have m := Star.alternating b (B⁻¹ *ᵥ z)
  rw [mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec,dotProduct_comm] at m
  exact m

theorem solve_column (u : IsUnit B.det) (i : V) :
    B *ᵥ (B⁻¹).col i = Star.unitVec K i := by
  rw [← mulVec_single_one,mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]

end
end FastLDMI.DTree
