import FastLDMI.DTree.Embed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Changes of coordinates outside a principal pivot

The new basis need not be invertible. Only the rows and columns on
the pivot set must be unchanged. This permits a previously unused
slot to be populated by an arbitrary combination of raw alternatives.
-/

def Leaves (s : Finset V) (M : Matrix V V K) :=
  ∀ i ∈ s, M i = Star.unitVec K i ∧ Mᵀ i = Star.unitVec K i

namespace Leaves
variable {s : Finset V} {M : Matrix V V K} {A B : Mat V K}

omit [Fintype V] in
theorem transposed (u : Leaves s M) : Leaves s Mᵀ := fun i n => ⟨(u i n).2,(u i n).1⟩

theorem cell (u : Leaves s M) (x : V → K) (i : V) (n : i ∈ s) :
    (M *ᵥ x) i = x i := by
  rw [mulVec,(u i n).1,Star.unit_dot]

theorem blend (u : Leaves s M) (x y : V → K) :
    M *ᵥ swapOn s x y = swapOn s (M *ᵥ x) y := by
  ext i
  by_cases m : i ∈ s
  · rw [u.cell _ _ m,swapOn,swapOn,if_pos m,if_pos m]
  rw [show swapOn s (M *ᵥ x) y i = (M *ᵥ x) i from if_neg m]
  refine sum_congr rfl fun j _ => ?_
  by_cases n : j ∈ s
  · have z : M i j = 0 := by
      change Mᵀ j i = _
      rw [(u j n).2]
      simp [show i ≠ j by intro e; exact m (e.symm ▸ n)]
    dsimp only; rw [z,zero_mul,zero_mul]
  rw [swapOn,if_neg n]

def applyMap (M : Matrix V V K) (A : Mat V K) : Matrix V V K := M * Matrix.of A * Mᵀ

theorem swap (u : Leaves s M) (x y : V → K) :
    swapOn s (M *ᵥ x) (Mᵀ *ᵥ y) = swapOn s (M *ᵥ x) y := by
  ext i
  by_cases m : i ∈ s
  · rw [swapOn,swapOn,if_pos m,if_pos m,u.transposed.cell _ _ m]
  rw [swapOn,swapOn,if_neg m,if_neg m]

theorem pivot (u : Leaves s M) (p : LDMI.Pivot A s B) :
    LDMI.Pivot (applyMap M A) s (applyMap M B) := by
  intro x
  change applyMap M B *ᵥ swapOn s x (applyMap M A *ᵥ x) =
    swapOn s (applyMap M A *ᵥ x) x
  simp only [applyMap,← mulVec_mulVec]
  have w := u.transposed.swap x (Matrix.of A *ᵥ Mᵀ *ᵥ x)
  rw [transpose_transpose] at w
  rw [u.transposed.blend,w]
  have h : Matrix.of B *ᵥ swapOn s (Mᵀ *ᵥ x) (Matrix.of A *ᵥ Mᵀ *ᵥ x) =
    swapOn s (Matrix.of A *ᵥ Mᵀ *ᵥ x) (Mᵀ *ᵥ x) := p _
  rw [h,u.blend,u.swap]

theorem alt (M : Matrix V V K) (p : Alt A) : Alt (applyMap M A) := by
  apply Star.alt_of_quad
  intro z
  rw [applyMap,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact Star.alternating (A:=Matrix.of A) p _

end Leaves

end
end FastLDMI.DTree
