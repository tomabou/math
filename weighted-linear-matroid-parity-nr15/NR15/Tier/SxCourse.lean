import NR15.Tier.SxDirect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


theorem Core.path (u : Core g color h) (e : g.point h = h)
    (m : InCore R h i) (p : i ≠ h) (z : D.c h = 0) :
    ∃ k, g.active k ∧ g.point k ≠ h ∧ (D.B *ᵥ g.vec k) h ≠ 0 ∧
      ∃ j, R.ofAxis j = R.ofAxis k ∧ D.c j ≠ 0 := by
  have q : g.point i = h := (congrArg g.pin (show R.ofAxis i = R.ofAxis h from m)).trans e
  have f : E.full (R.ofAxis i) := by rw [show R.ofAxis i = R.ofAxis h from m];exact u.live
  have w (j) (x : g.point j = h) (v : ¬g.active j) : j = h := by
    rw [Guide.active,ite_eq_left ((E.same (g.group.mp (x.trans e.symm))).mpr u.live)] at v
    exact (not_not.mp v).trans x
  by_contra y
  let P : I → Prop := fun k => k ≠ h ∧ ∃ j, g.point j = k ∧ D.c j ≠ 0
  have a : g.Closed P := by
    constructor
    · rintro b ⟨_,j,t,r⟩ d
      exact r (E.initial _ (by rw [← E.singleton (g.group.mp t.symm) (E.inactive d)]; exact d))
    · intro j s
      have v : ¬ g.active j := fun a => s (g.silence (.inl a))
      have a : g.vec j = axis F j := by
        by_cases b : E.full (R.ofAxis j)
        · rw [Guide.active,ite_eq_left b] at v
          exact (congrArg g.vec (not_not.mp v)).trans
            ((g.vector_pin b).trans (congrArg (axis F) (not_not.mp v).symm))
        exact g.trivial_vec b
      rw [a,dot_axis] at s
      exact ⟨fun t => s ((congrArg D.c (w _ t v)).trans z),j,rfl,s⟩
    intro k l b j t r
    have d : ¬ E.dark (R.ofAxis j) := fun a => r (by rw [D.form.skew,g.dark l a,neg_zero])
    by_cases x : g.point j = h
    · have v : ¬ g.active j := fun a => r (g.clear a l t.symm)
      rw [w _ x v,show g.vec h = axis F h from by simp [Guide.vec,Guide.coeff,e],axis_dot] at r
      obtain ⟨o,s,n⟩ := b.2
      exact (y ⟨k,l,b.1,r,o,u.solo _ (by rw [e];exact b.1) _ (g.group.mp s.symm),n⟩).elim
    have a₁ := u.out l (by rw [e];exact b.1) rfl
    have a₂ : color j = false := Bool.eq_false_iff.mpr (fun a =>
      x ((congrArg g.pin (show R.ofAxis j = R.ofAxis h from u.black _ a d)).trans e))
    apply (r _).elim
    apply sum_eq_zero
    intro o _
    by_cases a : g.vec j o = 0
    · rw [a,zero_mul]
    rw [u.white ((u.parallel j o a).trans a₂) a₁,mul_zero]
  exact (a.reaches (show g.active i by rw [Guide.active,ite_eq_left f,q];exact p)).1 q

end NR15.Petal
