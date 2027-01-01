import FastLDMI.Tier.Maximum.Base

/-! # Terminal positions at an arbitrary root -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}


def inflate (l : T → V) (u : T → K) := ∑ i, u i • Star.unitVec K (l i)

omit [Fintype V] in
theorem decompose {l : T → V} (b : Function.Injective l)
    (x : H V → K) :
    pos x = vacantPos (univ.image l) x + inflate l (pos x ∘ l) := by
  funext i
  by_cases e : i ∈ univ.image l
  · obtain ⟨j,_,rfl⟩ := mem_image.mp e
    simp [inflate,vacantPos,Star.unitVec,b.eq_iff,Pi.single_apply]
  have p (j : T) : i ≠ l j := fun v => e (mem_image.mpr ⟨j,mem_univ _,v.symm⟩)
  simp [inflate,vacantPos,Star.unitVec,p,fun j => Ne.symm (p j)]

theorem apply_inflate (B : Matrix V V K) (l : T → V) (u : T → K) (j : V) :
    (B *ᵥ inflate l u) j = ∑ i, B j (l i) * u i := by
  rw [mulVec,inflate]
  simp only [dotProduct_sum,dotProduct_smul,Star.dot_unit,smul_eq_mul,mul_comm]

theorem system {l : T → V} (a : Alt B) {u : T → K} {x : H V → K} {y : V → K}
    (p : pos x = y + inflate l u) (q : mom x = -(B *ᵥ pos x))
    (o : ∀ i, mom x (l i) = 0) :
    (-(B.submatrix l l)) *ᵥ u + (-(B.submatrix l id)) *ᵥ y = 0 ∧
      flow (-(B.submatrix l id)) B u y = Sum.elim y (mom x) := by
  have r : mom x = -(B *ᵥ y + B *ᵥ inflate l u) := by rw [q,p,mulVec_add]
  constructor
  · rw [neg_mulVec,neg_mulVec,add_comm,← neg_add]
    funext i
    have c := o i
    rw [r,Pi.neg_apply,Pi.add_apply,apply_inflate] at c
    exact c
  have e : (-(B.submatrix l id))ᵀ *ᵥ u = B *ᵥ inflate l u := by
    funext i
    rw [apply_inflate]
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro j _
    exact congrArg (· * u j) (a.skew i (l j)).symm
  rw [flow,e,r,sub_eq_add_neg,neg_add,add_comm]

theorem closed {Q Z : Rep V K} {l : T → V} (a : Alt B) (b : Function.Injective l)
    (h : Plane Z) (o : DTree.Root.Switch (univ.image l) Q Z)
    (y : DTree.Clear (-(B.submatrix l l)) (-(B.submatrix l id)) B Q) :
    Shows (slide B * Z) ∅ := by
  apply shown h
  intro x q r
  obtain ⟨v,w⟩ := o x q
  have g := decompose b x
  obtain ⟨e,k⟩ := system a g r (fun i => v _ (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨c,d⟩ := y _ _ e (k.symm ▸ w)
  rw [g,c,d]
  simp [inflate]


end
end FastLDMI.Tier.Maximum
