import NR15.Flag.GateBasis

/-! The choice of representative can be tested before the new output
column is added. The unused input axis witnesses an extension preserving
both representatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}


def advance (U : Submodule F (N → F)) (z : N → F) (b : F) (y : N → F) :=
  U ⊔ Submodule.span F {z + b • y}

theorem first (h : W ≤ U) : W ≤ advance U z b y := h.trans le_sup_left

theorem relation {f : Dual F (N → F)} (a : f ∈ tests (advance U z b y)) :
    f z = -b * f y := by
  have u := a (z + b • y) (show z + b • y ∈ advance U z b y from
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  rw [map_add,map_smul,smul_eq_mul,add_eq_zero_iff_eq_neg] at u
  rw [u,neg_mul]

theorem extend (h : z ∉ U ⊔ Submodule.span F {x,y}) (b : F)
    (e : Dual F (N → F)) (w : e ∈ tests U) :
    ∃ f ∈ tests (advance U z b y), e x = f x ∧ e y = f y := by
  obtain ⟨p,a,r⟩ := separate h
  have ax := a x (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have ay := a y (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  let c := e (z + b • y) / p z
  let f := e - c • p
  refine ⟨f,?_,by simp [f,ax],by simp [f,ay]⟩
  have u : U ≤ LinearMap.ker f := by
    intro t k
    rw [LinearMap.mem_ker]
    simp [f,w _ k,a _ (Submodule.mem_sup_left k)]

  have v : Submodule.span F {z + b • y} ≤ LinearMap.ker f := by
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    change e (z + b • y) - c * p (z + b • y) = 0
    rw [map_add p,map_smul,ay,smul_zero,add_zero,sub_eq_zero]
    exact (div_mul_cancel₀ _ r).symm
  exact fun _ k => LinearMap.mem_ker.mp (sup_le u v k)

theorem visible (h : z ∉ U ⊔ Submodule.span F {y,y}) (w : y ∉ U) (k : b ≠ 0) :
    ∃ f ∈ tests (advance U z b y), f z ≠ 0 := by
  obtain ⟨e,z,a⟩ := separate w
  obtain ⟨f,t,c,_⟩ := extend h b e z
  exact ⟨f,t,by rw [relation t,← c];exact mul_ne_zero (neg_ne_zero.mpr k) a⟩

end NR15.Flag.Pf.Tag.Setting
