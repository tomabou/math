import NR53.Unwind

/-! The change of coordinates on the generated space is injective.
Surjectivity on that same space gives the reverse inclusion, and
transfers the orthogonality relations back to physical contacts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k : H}
  {x z : I → F} [Infinite F] (g : D.Generic t)
include g

theorem Target.lift (a : R.Target t x) :
    ∃ w, D.Generates t w ∧ D.pass t *ᵥ w = x := by
  let L : (I → F) →ₗ[F] (I → F) := (R.unwind t).comp (D.pass t).mulVecLin
  have m : ∀ v ∈ D.Z t, L v ∈ D.Z t := by
    intro v hv
    exact Target.pull g (maps_to g R hv)
  let f : D.Z t →ₗ[F] D.Z t := L.restrict m
  have h : Function.Injective f := by
    intro u v e
    have r : R.unwind t (D.pass t *ᵥ u.val) = R.unwind t (D.pass t *ᵥ v.val) :=
      congrArg Subtype.val e
    exact Subtype.ext (g.good.mreg.inject (unwind_inj g R r))
  obtain ⟨w,e⟩ := LinearMap.surjective_of_injective h ⟨R.unwind t x,a.pull g⟩
  exact ⟨w.val,w.property,unwind_inj g R (congrArg Subtype.val e)⟩

theorem Target.test (a : R.Target t x) (h : D.Annihilates z) : z ⬝ᵥ x = 0 := by
  obtain ⟨w,p,rfl⟩ := a.lift g
  exact g.in_span h p

theorem Target.input_zero (a : R.Target t x) : D.c ⬝ᵥ x = 0 :=
  a.test g (fun _ h => h.good.orthogonal _)

theorem Target.contact_zero (a : R.Target t x) {i : I} (h : D.row t i = 0) :
    (D.B *ᵥ x) i = 0 := by
  obtain ⟨w,p,rfl⟩ := a.lift g
  rw [mulVec_mulVec]
  exact g.zero_all h p

theorem Target.separate (a : R.Target t x) (full : R.Full t k) (e : R.Away t k x)
    (h : R.Here t k z) (p : z ⬝ᵥ R.normal t k = 0) : z ⬝ᵥ D.B *ᵥ x = 0 := by
  obtain ⟨w,b,rfl⟩ := a.lift g
  let v := (R.inner t k)⁻¹ *ᵥ z
  have u : R.inner t k *ᵥ v = z := R.pull_normal g k _
  have q : R.Here t k v := R.inner_out _ _ (by rw [u]; exact h)
  have l : v ⬝ᵥ D.row t = 0 := by rw [← R.normal_test g k,u,p]
  have m := e.eq
  rw [cut_pass R g k] at m
  have r : R.inside t k *ᵥ D.formAt t *ᵥ w = -R.cut t k w :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans m)
  have s : D.B *ᵥ D.pass t *ᵥ w = D.formAt t *ᵥ w := by rw [mulVec_mulVec]; rfl
  rw [s,← u,dotProduct_comm,← dotProduct_transpose_mulVec,
    R.inner_dual g,add_mulVec,one_mulVec,← mulVec_mulVec,r,mulVec_neg,← sub_eq_add_neg,
    ← mulVec_sub]
  exact remote_all g full q l b

theorem given (R : Hubs D H) : R.Target t (D.out t) := by
  have e : D.out t = D.L t *ᵥ D.row t := g.good.response _
  rw [e]
  constructor
  · intro k _
    have a : Alt (R.inside t k) := (g.1 _).localAlt
    rw [← R.inside_eq,dotProduct_comm,a.skew,dotProduct_comm _ (R.inside _ _ *ᵥ _),
      R.normal_dot g,neg_zero]
  · intro k b
    classical
    rw [← R.inside_eq,inside,Family.part,sum_mulVec]
    apply Line.sum
    intro i hi
    rw [smul_mulVec]
    apply Line.smul
    have d := ((mem_filter.mp hi).2).locked g b
    rw [R.act,← d,not_ne_iff.mp b,zero_smul,zero_sub]
    refine ⟨⟨_,(neg_smul _ _).symm⟩,fun s => ?_⟩
    rw [s (R.tip i) d.symm,zero_smul,neg_zero]

theorem Silent.initial (a : R.Silent t k) (i) (hi : R.ofAxis i = k) : D.c i = 0 := by
  have b := (given g R).contact_zero g (a _ hi)
  have m : D.c i + (D.B *ᵥ D.out t) i = 0 := a _ hi
  rwa [b,add_zero] at m

end NR53.Skew.Hubs
