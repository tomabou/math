import NR53.VirtualSpan

/-! A pivot change reads a prescribed functional as the pivot
coordinate. The pivot vector absorbs its own nonzero scale. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

variable {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)} {j : I} {f g : I → F}

omit [Fintype I] [DecidableEq I] in
theorem first_push (L : (I → F) →ₗ[F] (J → F)) (x : Ext F (I → F)) :
    firstVec (push L x) = L (firstVec x) := by
  ext i
  change vac (cut (coord F i) (push L x)) = _
  rw [cut_push,vac_push,← eval_first]
  rfl

def rebase (j : I) (f : I → F) : (I → F) →ₗ[F] (I → F) where
  toFun x := x + (f ⬝ᵥ x - x j) • axis F j
  map_add' := by
    intro x y
    simp only [dotProduct_add,Pi.add_apply,add_smul,sub_smul]
    abel
  map_smul' := by
    intro c x
    simp [dotProduct_smul,smul_sub,smul_add,sub_smul,mul_smul]

@[simp] theorem rebase_same (j : I) (f x : I → F) : rebase j f x j = f ⬝ᵥ x := by
  simp [rebase,axis]

theorem rebase_other {i : I} (e : i ≠ j) (f x : I → F) : rebase j f x i = x i := by
  simp [rebase,axis,e]

theorem rebase_project (v : f j ≠ 0) (z : I → F) (h : z j = 0) :
    ∃ u, f ⬝ᵥ u = 0 ∧ rebase j f u = z ∧ ∀ i, i ≠ j → u i = z i := by
  let u := z - (f ⬝ᵥ z / f j) • axis F j
  have q : f ⬝ᵥ u = 0 := by
    rw [show u = _ - _ from rfl,dotProduct_sub,dotProduct_smul,dot_axis,smul_eq_mul,
      div_mul_cancel₀ _ v,sub_self]
  have w (i : I) (e : i ≠ j) : u i = z i := by simp [u,axis,e]
  refine ⟨u,q,?_,w⟩
  ext i
  by_cases e : i = j
  · subst i; rw [rebase_same,q,h]
  · rw [rebase_other e,w _ e]

theorem rebase_response (f : I → F) (j : I) (x : Ext F (I → F)) :
    response (coord F j) (push (rebase j f) x) =
      rebase j f (response (dotProductEquiv F I f) x) := by
  have e : (coord F j).comp (rebase j f) = dotProductEquiv F I f := by
    apply LinearMap.ext; intro v; exact rebase_same _ _ _
  rw [response,response,LinearMap.comp_apply,cut_push,e,first_push,LinearMap.comp_apply]

theorem Exposure.vector (l : ∀ i, f i ≠ 0 → p i ≤ w ∧ s i = b)
    (r : ∀ i, g i = if p i = w then f i else 0) :
    Exposure p s w b (gen F f) (gen F g) := by
  have m (v : I → F) : gen F v = ∑ i, v i • basisElt F i := by
    have e : v = ∑ i, v i • axis F i := by
      ext i; exact (embed_at (f := id) Function.injective_id v i).symm
    conv => lhs; rw [e,map_sum]
    simp only [map_smul]
  rw [m,m]
  apply Exposure.sum
  intro i _
  rw [r]
  by_cases q : f i = 0
  · simp only [q,ite_self,zero_smul]; exact .zero
  have z := l i q
  split
  next e => exact ((atom p s i).scale _).change e z.2
  next e =>
    rw [zero_smul]
    exact (((atom p s i).scale _).up (lt_of_le_of_ne z.1 e)).change rfl z.2

end NR53.Wedge
