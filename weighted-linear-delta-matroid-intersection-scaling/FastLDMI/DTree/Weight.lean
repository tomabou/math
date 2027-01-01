import FastLDMI.DTree.Congruence

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Replacing the private slot by a linear combination -/

def mix (i : V) (r : I → V) (u : I → K) : Matrix V V K :=
  (1 : Matrix V V K).updateRow i (∑ j, u j • Star.unitVec K (r j))

def mixed (i : V) (r : I → V) (u : I → K) (A : Mat V K) : Mat V K :=
  Leaves.applyMap (mix i r u) A

def mixedCol (i : V) (r : I → V) (u : I → K) (y : V → K) : V → K :=
  Function.update y i (u ⬝ᵥ (y ∘ r))

variable {s : Finset V} {A Z : Mat V K} {r₀ : I → V} {j : V}

omit [Fintype V] [DecidableEq I] in
theorem mix_clean (n : i ∉ s) (b : ∀ j, r₀ j ∉ s) (u : I → K) :
    Leaves s (mix i r₀ u) := by
  intro k m
  have x : k ≠ i := fun e => n (e ▸ m)
  constructor
  · rw [mix,updateRow_ne x]
    ext j
    simp [Matrix.one_apply,Star.unitVec,Pi.single_apply,eq_comm]
  ext l
  by_cases e : l = i
  · subst l
    rw [transpose_apply,mix,updateRow_self,Finset.sum_apply]
    have d (j : I) : k ≠ r₀ j := fun z => b _ (z ▸ m)
    simp [d,Ne.symm x]
  rw [transpose_apply,mix,updateRow_ne e]
  simp [Matrix.one_apply,Star.unitVec,Pi.single_apply]

omit [DecidableEq I] in
theorem mix_vec (i : V) (r : I → V) (u : I → K) (y : V → K) :
    mix i r u *ᵥ y = mixedCol i r u y := by
  ext l
  by_cases e : l = i
  · subst l
    rw [mulVec,mix,updateRow_self,mixedCol,Function.update_self,sum_dotProduct]
    simp only [smul_dotProduct,Star.unit_dot,smul_eq_mul]; rfl
  rw [mulVec,mix,updateRow_ne e,mixedCol,Function.update_of_ne e]
  exact congrFun (one_mulVec y) l

omit [DecidableEq I] in
theorem mixed_alt (a : Alt A) (i : V) (r : I → V) (u : I → K) :
    Alt (mixed i r u A) :=
  Leaves.alt _ a

omit [DecidableEq I] in
theorem mixed_pivot (p : Pivot A s Z) (n : i ∉ s) (b : ∀ j, r₀ j ∉ s) (u : I → K) :
    Pivot (mixed i r₀ u A) s (mixed i r₀ u Z) :=
  (mix_clean n b u).pivot p

omit [DecidableEq I] in
theorem mixed_other (A : Mat V K) (i : V) (r : I → V) (u : I → K) {l m : V}
    (n : m ≠ i) :
    mixed i r u A l m = mixedCol i r u (fun k => A k m) l := by
  have e : (mix i r u) m = Star.unitVec K m := by
    rw [mix,updateRow_ne n]
    ext j; simp [Matrix.one_apply,Star.unitVec,Pi.single_apply,eq_comm]
  change ((mix i r u * Matrix.of A) * (mix i r u)ᵀ) l m = _
  change ((mix i r u * Matrix.of A) l) ⬝ᵥ (mix i r u m) = _
  rw [e,Star.dot_unit,← mix_vec]
  rfl

omit [DecidableEq I] in
theorem mixed_out (A : Mat V K) (i : V) (r : I → V) (u : I → K) {l m : V}
    (n : m ≠ i) (q : l ≠ i) : mixed i r u A l m = A l m := by
  rw [mixed_other A _ _ _ n,mixedCol,Function.update_of_ne q]

omit [DecidableEq I] in
theorem mixed_cross (a : Alt A) (i : V) (r : I → V) (u : I → K) {l : V}
    (n : l ≠ i) : mixed i r u A l i = u ⬝ᵥ (fun j => A l (r j)) := by
  rw [(mixed_alt a i r u).skew,mixed_other A _ _ _ n,mixedCol,Function.update_self,
    dotProduct,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply,a.skew _ l,mul_neg,neg_neg]

end
end FastLDMI.DTree
