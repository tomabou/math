import NR53.Guide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Paint
open Matrix NR53.Skew NR53.Skew.Hubs
variable {F I C U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {A B : Matrix I I F} {γ : I → C}

theorem slice_mul (a : Graded A γ id) (x : I → F) (c : C) :
    slice γ c (A *ᵥ x) = A *ᵥ slice γ c x := by
  funext i
  change _ = A i ⬝ᵥ slice γ c x
  rw [←slice_dot]
  by_cases h : γ i = c
  · have u : slice γ c (A i) = A i := by
      funext j
      by_cases v : A i j = 0
      · simp [slice,v]
      simp [slice,a _ _ v,h]
    rw [u,slice,ite_eq_left h];rfl
  have u : slice γ c (A i) = 0 := by
    funext j
    by_cases v : A i j = 0
    · simp [slice,v]
    simp [slice,a _ _ v,h]
  rw [u,slice,ite_eq_right h,zero_dotProduct]

theorem sliced (a : Graded A γ id) (b : Graded B γ id) (g : Good A B)
    (x : I → F) (c : C) : slice γ c (w A B x) = w A B (slice γ c x) := by
  apply g.unique
  conv_lhs =>
    rw [g.response,y,slice_mul b,show slice γ c (x + A *ᵥ w A B x) =
      slice γ c x + slice γ c (A *ᵥ w A B x) from by
        funext j; simp [slice];split <;> simp_all,slice_mul a]

structure Constant (R : Hubs D H) (γ : I → C) : Prop where
  block : ∀ i j, R.ofAxis i = R.ofAxis j → γ i = γ j
  edge : Graded D.B γ id

theorem Constant.grades (h : Constant R γ) (t : U → F) : Graded (D.L t) γ id := by
  intro i j n
  by_contra z
  apply n
  unfold Family.L Family.part
  rw [Matrix.sum_apply]
  refine sum_eq_zero (fun u _ => ?_)
  have d : R.ofAxis i ≠ R.tag u ∨ R.ofAxis j ≠ R.tag u := by
    by_contra! p
    exact z (h.block _ _ (p.2.trans p.1.symm))
  rw [Matrix.smul_apply]
  have k {i : I} (a : R.ofAxis i ≠ R.tag u) :
      axis F (R.tip u) i = 0 ∧ axis F (R.hub (R.ofAxis (R.tip u))) i = 0 := by
    have m : i ≠ R.tip u := fun e => a (congrArg _ e)
    have b : i ≠ R.hub (R.ofAxis (R.tip u)) := fun e => a ((congrArg _ e).trans (R.own _))
    simp [axis,m,b]
  rw [R.direction,biv,Matrix.sub_apply,vecMulVec_apply,vecMulVec_apply]
  rcases d with e|e <;> simp [(k e).1,(k e).2]

theorem Constant.over (h : Constant R γ) (K : Type) [Field K] [Algebra F K] :
    Constant (R.over K) γ := by
  refine ⟨h.block,fun i j q => h.edge i j ?_⟩
  intro u; apply q
  change algebraMap F K (D.B i j) = 0
  rw [u,map_zero]

variable {z : I → F} {S : Finset U} {x : I → F}
theorem Constant.protect (h : Constant R γ) (p : x ∈ R.W S z) (c : C) :
    slice γ c z ⬝ᵥ x = 0 := by
  apply p
  let K := FractionRing (Polynomial F)
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) K)
  rw [←R.blocks_over K,blocks_out]
  intro t _ b
  have g := h.over K
  let y := algebraMap F K ∘ z
  have j : algebraMap F K ∘ slice γ c z = slice γ c y := by
    funext i; simp [slice,y];split <;> simp
  rw [j,← show y = algebraMap F K ∘ z from rfl, slice_dot,
    sliced g.edge (g.grades t) (b univ)]
  have q : slice γ c (w (D.over K).B ((D.over K).L t) (slice γ c y)) =
      w (D.over K).B ((D.over K).L t) (slice γ c y) := by
    rw [sliced g.edge (g.grades t) (b univ),
      show slice γ c (slice γ c y) = slice γ c y from by funext i;by_cases e : γ i = c <;> simp [slice,e]]
  exact (congrArg (dotProduct y) q.symm).trans ((slice_dot ..).symm.trans
    ((b univ).orthogonal _))

theorem Constant.silent (h : Constant R γ) (p : x ∈ R.W S z) (i : I)
    (u : ∀ j, γ j = γ i → z j = 0) : x i = 0 := by
  rw [← axis_dot x i]
  apply p
  let K := FractionRing (Polynomial F)
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) K)
  rw [←R.blocks_over K,blocks_out]
  intro t _ b
  have g := h.over K
  have a : algebraMap F K ∘ axis F i = axis K i := by
    funext j; by_cases e : j = i <;> simp [axis,e]
  rw [a,axis_dot]
  have q : slice γ (γ i) (algebraMap F K ∘ z) = 0 := by
    funext j
    by_cases e : γ j = γ i
    · simp [slice,e,u _ e]
    simp [slice,e]
  have k := sliced g.edge (g.grades t) (b univ) (algebraMap F K ∘ z) (γ i)
  rw [q,show w (D.over K).B ((D.over K).L t) 0 = 0 by simp [w]] at k
  simpa [slice] using congrFun k i

end Paint
end NR15.Root.High
