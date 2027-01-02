import NR15.Root.FullPost

/-! The exact local equality matrix is determined by its restriction
to the trial hyperplane. A rank-two change would turn some nonempty
choice into a regular matrix. This uses neither determinants nor a
factorial and works over arbitrary fields. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Skew Matrix Finset NR15.Root.Flag
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K B : Matrix I I F} {h : I → I} {f g x : I → F} {S : Finset I}


theorem correction_row (e : ∀ i j, B i j = K i j + f i * g j - g i * f j)
    (a : f ⬝ᵥ x = 0) : B *ᵥ x = K *ᵥ x + (g ⬝ᵥ x) • f := by
  funext i
  have z : B i = K i + f i • g - g i • f := by
    funext j
    exact e _ _
  rw [mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,z,sub_dotProduct,
    add_dotProduct,smul_dotProduct,smul_dotProduct,a,smul_zero,sub_zero,
    smul_eq_mul,mul_comm (f i)]
  rfl

theorem no_correction_hit (e : ∀ i j, B i j = K i j + f i * g j - g i * f j)
    (a : Alt K) (s : Flat K S) (b : Flat B S) : ¬Hit K S f g := by
  intro t
  obtain ⟨x,r,u,n⟩ := b f
  obtain ⟨z,v,_⟩ := t.ray s
  obtain ⟨y,m,q⟩ := v.witness s
  have w := r.dot m.1
  rw [correction_row e u,dotProduct_add,m.ann a r.1,zero_add,dotProduct_smul,
    smul_eq_mul,dotProduct_comm y f] at w
  have k := (mul_eq_zero.mp w).resolve_right q
  refine n (t _ ⟨r.1,?_⟩ u k)
  intro i l
  have d := r.2 i l
  rwa [correction_row e u,k,zero_smul,add_zero] at d

theorem fixed_form (e : ∀ i j, B i j = K i j + f i * g j - g i * f j)
    (a : NR15.Root.DNS.Spine.Stars K h)
    (u : Filled K h univ f)
    (b : ∀ S, Live h univ S → Flat B S) : B = K := by
  have v := u g (fun S z => no_correction_hit e a.form
    (flat_choice a z.2.1 z.2.2) (b S z))
  ext i j
  have d : f i • axis F j - f j • axis F i ∈ NR15.Root.Flag.slice univ f := by
    refine ⟨fun k m => (m (mem_univ k)).elim,?_⟩
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have l := v _ d
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul,smul_eq_mul,sub_eq_zero,mul_comm (f j)] at l
  rw [e,l,add_sub_cancel_right]

end NR15.Flag.Aux
