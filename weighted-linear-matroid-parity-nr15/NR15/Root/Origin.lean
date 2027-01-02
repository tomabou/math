import NR15.Root.Ordering

/-! When the start is a physical hub row, no response reaches the source star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Classical
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {T : Finset U}
  {k l : H} {i j : I} {x y : I → F}

variable (n : NeutralFree D.B R.ofAxis R.hub) (src : D.c = D.B (R.hub k))
include n src

theorem avoids {z : I → F} (a : R.success z T) (u : Ports T) : R.ofAxis (R.port T u) ≠ k := by
  classical
  obtain ⟨j,b⟩ := u
  rw [owner]
  intro e
  let v : Ports T := (j,true)
  have h : R.port T v = R.hub k := congrArg R.hub e
  have m := choice_singular (c:=D.c) (z:=z) (T:=T) n a
  obtain ⟨w,l,_⟩ := of_test (Binary.restricted D.form (R.port T)) m a
  have clear : (D.c ∘ R.port T) ⬝ᵥ axis F v = 0 := by
    rw [dot_axis,Function.comp_apply,src,h]
    exact D.form.diagonal _
  have u : D.B.submatrix (R.port T) (R.port T) *ᵥ axis F v = (-1:F) • (D.c ∘ R.port T) := by
    ext x
    change (D.B.submatrix (R.port T) (R.port T)) x ⬝ᵥ axis F v = _
    rw [dot_axis,submatrix_apply,h]
    rw [Pi.smul_apply,smul_eq_mul,neg_one_mul,Function.comp_apply,src,D.form.entry]
  exact neg_ne_zero.mpr one_ne_zero (l.unique clear u).1

theorem quiet (a : x ∈ R.W univ D.c) (e : R.ofAxis i = k) : x i = 0 := by
  rw [← axis_dot x]
  apply a
  intro T _ t
  have h : axis F i ∘ R.port T = 0 := by
    ext u
    have b : R.port T u ≠ i := fun r => avoids n src t _ ((congrArg _ r).trans e)
    simp [axis,b]
  change R.success (axis F i) T at t
  obtain ⟨_,_,_,b⟩ := (test_iff (Binary.restricted D.form (R.port T))).mp t
  rw [h,zero_dotProduct,zero_mul,add_zero] at b
  exact b rfl

theorem origin (E : R.Resolution) : E.dark k := by
  by_contra a
  have hub := R.own k
  have m : ¬space E k (axis F (R.hub k)) := by
    intro u
    have e := quiet n src (whole a u) hub
    simp [axis] at e
  by_cases h : E.full k
  · have ready : R.hub k ∈ scope E k := inside_scope ..
    have nz : E.row k (R.hub k) ≠ 0 := by
      intro e
      apply m
      rw [space,ite_eq_left h]
      exact ⟨Schur.On.single ready _,by rw [dot_axis,e]⟩
    obtain ⟨i,v⟩ := R.exists_tip k
    have t := R.diff i
    rw [v] at t
    have tip : R.tip i ∈ scope E k := by rw [mem_scope,v]; exact E.eqv.refl _
    let y := E.row k (R.hub k) • axis F (R.tip i) -
      E.row k (R.tip i) • axis F (R.hub k)
    have w : space E k y := by
      rw [space,ite_eq_left h]
      refine ⟨?_,?_⟩
      · intro j e
        have x : j ≠ R.tip i := fun b => e (b.symm ▸ tip)
        have z : j ≠ R.hub k := fun b => e (b.symm ▸ ready)
        simp [y,axis,x,z]
      unfold y
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,
        dot_axis,dot_axis,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    have e := quiet n src (whole a w) v
    simp [y,axis,t,nz] at e
  apply m
  rw [space,ite_eq_right h]
  exact lone_axis _

end NR15.Root.Path
