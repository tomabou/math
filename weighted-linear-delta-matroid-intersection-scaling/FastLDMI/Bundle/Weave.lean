import FastLDMI.Ports.Existence

/-!
# Direct sums of changes of coordinates

The identities are statements on actual arrays and hence also identify
the physical axes of the new chart.
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
variable {V I K : Type} (g : V → I) [Field K] [DecidableEq I]

abbrev Changes {V I : Type} (g : V → I) (K : Type) := ∀ i, Change (Part g i) K
abbrev Squares {V I : Type} (g : V → I) (K : Type) := ∀ i, Matrix (Part g i) (Part g i) K

def weave (C : Changes g K) : Change V K :=
  Matrix.of (joinH g fun i j => loneH g i (C i j))

def blocks (C : Squares g K) : Matrix V V K :=
  Matrix.of (joinV g fun i j => loneV g i (C i j))

theorem weave_row (C : Changes g K) (i : I) (j : H (Part g i)) :
    weave g C (here g i j) = loneH g i (C i j) :=
  congrFun (atH_joinH g (fun k u => loneH g k (C k u)) i) j

theorem blocks_row (C : Squares g K) (i : I) (j : Part g i) :
    blocks g C j.val = loneV g i (C i j) :=
  congrFun (atV_joinV g (fun k u => loneV g k (C k u)) i) j

variable [Fintype V] [Fintype I]

theorem dot_over (x y : H V → K) :
    x ⬝ᵥ y = ∑ i, atH g i x ⬝ᵥ atH g i y := by
  simp only [dotProduct,Fintype.sum_sum_type,sum_add_distrib]
  rw [sum g (fun j => x (inl j) * y (inl j)),sum g (fun j => x (inr j) * y (inr j))]
  rfl

theorem dot_loneH (i : I) (x : H (Part g i) → K) (y : H V → K) :
    loneH g i x ⬝ᵥ y = x ⬝ᵥ atH g i y := by
  rw [dot_over g,sum_eq_single i]
  · rw [atH_lone]
  · exact fun j _ n => by rw [atH_lone_ne g n,zero_dotProduct]
  · simp

theorem weave_mv (C : Changes g K) (i : I) (x : H V → K) :
    atH g i (weave g C *ᵥ x) = C i *ᵥ atH g i x := by
  ext j
  change weave g C (here g i j) ⬝ᵥ x = _
  rw [weave_row,dot_loneH]; rfl

theorem blocks_mv (C : Squares g K) (i : I) (x : V → K) :
    atV g i (blocks g C *ᵥ x) = C i *ᵥ atV g i x := by
  ext j
  change blocks g C j.val ⬝ᵥ x = _
  rw [blocks_row,dot_lone]; rfl

variable [DecidableEq V]

theorem weave_direct (C : Changes g K) (P : Family g K) :
    weave g C * direct g P = direct g (fun i => C i * P i) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  refine eqH g fun i => ?_
  rw [← mulVec_mulVec,weave_mv,direct_mv,direct_mv,mulVec_mulVec]

theorem weave_mul (C D : Changes g K) :
    weave g C * weave g D = weave g (fun i => C i * D i) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  refine eqH g fun i => ?_
  rw [← mulVec_mulVec,weave_mv,weave_mv,weave_mv,mulVec_mulVec]

theorem weave_one : weave g (fun _ => (1 : Change _ K)) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  refine eqH g fun i => ?_
  rw [weave_mv,one_mulVec,one_mulVec]

theorem weave_unit {C : Changes g K} (u : ∀ i, IsUnit (C i).det) :
    IsUnit (weave g C).det := by
  apply unit_iff.mpr
  intro x e
  refine eqH g fun i => ?_
  rw [atH_zero]
  apply unit_iff.mp (u i)
  rw [← weave_mv,e,atH_zero]

theorem weave_inv {C : Changes g K} (u : ∀ i, IsUnit (C i).det) :
    (weave g C)⁻¹ = weave g (fun i => (C i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [weave_mul]
  have e : (fun i => C i * (C i)⁻¹) = fun _ => 1 := funext fun i => mul_nonsing_inv _ (u i)
  rw [e,weave_one]

theorem weave_iso {C : Changes g K} (u : ∀ i, Iso (C i)) : Iso (weave g C) := by
  refine ⟨weave_unit g (fun i => (u i).unit),fun x => ?_⟩
  rw [energy_sum g,energy_sum g x]
  exact sum_congr rfl fun i _ => by rw [weave_mv,(u i).energy]

end FastLDMI.Polar.Bundle
