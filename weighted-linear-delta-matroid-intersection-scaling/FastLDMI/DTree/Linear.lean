import FastLDMI.DTree.Channel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Linearity of replacing exactly one child -/

namespace Channel

variable {j : I}

omit [Fintype V] [Fintype I] in
theorem dir_atom_ne (a : Heads g) (j : I) (i : Part g j) (n : i ≠ a j) :
    dir a j (Star.unitVec K i) = Star.unitVec K i.val := by
  have e : away (a j) (Star.unitVec K i) = Star.unitVec K i := by
    ext k; by_cases d : k = a j
    · subst k; simp [away,Ne.symm n]
    simp [away,d]
  rw [dir,e]
  ext k
  by_cases d : g k = j
  · simp [loneV,d,Star.unitVec,Pi.single_apply,Subtype.ext_iff]
  have m : k ≠ i.val := fun e => d (by rw [e,i.property])
  simp [loneV,d,m]

omit [Fintype V] [Fintype I] in
theorem dir_atom_eq (a : Heads g) (j : I) : dir a j (Star.unitVec K (a j)) = 0 := by
  have e : away (a j) (Star.unitVec K (a j)) = 0 := by
    ext k; by_cases d : k = a j <;> simp [away,d]
  rw [dir,e]
  ext k; simp [loneV]

theorem dir_dot (a : Heads g) (j : I) (w : Part g j → K) (q : V → K) :
    q ⬝ᵥ dir a j w = w ⬝ᵥ (fun i => q ⬝ᵥ dir a j (Star.unitVec K i)) := by
  rw [dotProduct_comm q,dir,dot_lone]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  by_cases u : i = a j
  · subst i
    rw [dir_atom_eq,dotProduct_zero]
    simp [away]
  rw [dir_atom_ne _ _ _ u,Star.dot_unit]
  simp [away,u,atV]

omit [Fintype I] [DecidableEq T] [Fintype T] in
theorem bump_linear (a : Heads g) (j : I) (w : Part g j → K) (x : Channel g T K) :
    bump a x (.arm j w) =
      w ⬝ᵥ (fun i => bump a x (.arm j (Star.unitVec K i))) := by
  cases x with
  | pole _ | arm _ _ => exact (dotProduct_zero w).symm
  | hub k =>
    by_cases u : k = j
    · subst k
      have e : (fun i => bump a (.hub j : Channel g T K) (.arm j (Star.unitVec K i))) =
          Star.unitVec K (a j) := by
        ext i
        simp [bump,Star.unitVec,Pi.single_apply,eq_comm]
      rw [e,Star.dot_unit,bump,if_pos rfl]
    simp [bump,u,dotProduct]

omit [DecidableEq T] [Fintype T] in
theorem linear (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (j : I) (w : Part g j → K) (x : Channel g T K) :
    pair a E F B x (.arm j w) =
      w ⬝ᵥ (fun i => pair a E F B x (.arm j (Star.unitVec K i))) := by
  have v (p : V → K) :
      -(p ⬝ᵥ B *ᵥ dir a j w) =
        w ⬝ᵥ (fun i => -(p ⬝ᵥ B *ᵥ dir a j (Star.unitVec K i))) := by
    simp only [dotProduct_mulVec]
    rw [dir_dot,dotProduct,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => (mul_neg ..).symm
  have y := bump_linear (T:=T) a j w x
  cases x with
  | pole u => simpa [pair,pinAt,bump] using dir_dot a j w (F u)
  | hub k =>
    simp only [pair,pinAt,bump,add_zero]
    simp only [bump] at y
    rw [v,y,← dotProduct_sub]; rfl
  | arm k z => simpa [pair,pinAt,bump] using v (dir a k z)

end Channel

end
end FastLDMI.DTree
