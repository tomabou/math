import FastLDMI.DTree.Linear

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Single-column replacement over an arbitrary field

An alternating matrix is allowed to change on one row and the
corresponding column. The update succeeds exactly when the new row
has nonzero product with one old inverse column. There is no division
by two, even in the proof.
-/

variable {A C : Matrix V V K} {u : V → K}

omit [Fintype V] in
theorem isolated_vector (h : V) (u : V → K) (e : ∀ j, j ≠ h → u j = 0) :
    u = u h • Star.unitVec K h := by
  ext j
  by_cases v : j = h
  · subst j; simp [Star.unitVec]
  simp [e _ v,v]

theorem differs {y : V → K} (b : ∀ i j, i ≠ h → j ≠ h → A i j = C i j)
    (m : y h = 0) {i : V} (n : i ≠ h) : (A *ᵥ y) i = (C *ᵥ y) i := by
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = h
  · subst j; rw [m,mul_zero,mul_zero]
  exact congrArg (· * y j) (b _ _ n e)

theorem exchange (a : Alt A) (u₀ : IsUnit A.det) (b : Alt C)
    (m : ∀ i j, i ≠ h → j ≠ h → A i j = C i j) :
    IsUnit C.det ↔ C h ⬝ᵥ (A⁻¹).col h ≠ 0 := by
  let y := (A⁻¹).col h
  have dy : y h = 0 := (inv_alt a u₀).diag h
  have yy : A *ᵥ y = Star.unitVec K h := solve_column u₀ h
  have cy : C *ᵥ y = (C h ⬝ᵥ y) • Star.unitVec K h := by
    apply isolated_vector
    intro j n
    rw [← differs m dy n,yy]
    simp [n]
  constructor
  · intro u w
    change C h ⬝ᵥ y = 0 at w
    rw [w,zero_smul] at cy
    have q := unit_iff.mp u _ cy
    rw [q,mulVec_zero] at yy
    simpa [Star.unitVec] using congrFun yy h
  intro w
  apply unit_iff.mpr
  intro z e
  have zk := Star.alternate b y z
  rw [e,dotProduct_zero,cy,dotProduct_smul,Star.dot_unit,smul_eq_mul,
    eq_comm,neg_eq_zero] at zk
  have j : z h = 0 := (mul_eq_zero.mp zk).resolve_left w
  have az := isolated_vector h (A *ᵥ z) (fun i n => (differs m j n).trans (congrFun e _))
  let t := (A *ᵥ z) h
  have q : z = t • y := by
    have i : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((A.isUnit_iff_isUnit_det).mpr u₀)
    apply i
    rw [mulVec_smul,yy]
    exact az
  have p : C h ⬝ᵥ z = 0 := congrFun e h
  rw [q,dotProduct_smul,smul_eq_mul] at p
  rw [q,(mul_eq_zero.mp p).resolve_right w,zero_smul]

end
end FastLDMI.DTree
