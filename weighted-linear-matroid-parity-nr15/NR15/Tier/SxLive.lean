import NR15.Tier.SxDelta
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


theorem Core.quiet (u : Core g color h) (e : g.point h = h) (n : D.c h = 0)
    (t : g.point k = h) : D.c k = 0 := by
  by_cases d : k = h
  · rwa [d]
  have q : E.full (R.ofAxis k) := (E.same (g.group.mp (t.trans e.symm))).mpr u.live
  have b := g.silence (.inl (show g.active k by rw [Guide.active,ite_eq_left q,t];exact d))
  rw [Guide.vec,t,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,n,smul_zero,sub_zero] at b
  exact b

theorem Core.living (u : Core g color h) (e : g.point h = h) (n : D.c h = 0)
    (t : Twin R i j) (w : D.c i ≠ 0 ∨ D.c j ≠ 0) :
    ∃ k, R.ofAxis k = R.ofAxis i ∧ g.active k ∧ g.point k ≠ g.point h := by
  have q : g.point i ≠ g.point h := fun d =>
    w.elim (fun a => a (u.quiet e n (d.trans e)))
      (fun a => a (u.quiet e n ((congrArg g.pin t.right).trans (d.trans e))))
  by_cases f : E.full (R.ofAxis i)
  · have z := t.old_pin u.visible u.prefer (u.solo _ q) f
    have p : g.point j = g.point i := congrArg g.pin t.right
    exact ⟨j,t.right,by rw [Guide.active,t.right,ite_eq_left f,p,z];exact t.diff.symm,by rw [p];exact q⟩
  refine ⟨i,rfl,?_,q⟩
  rw [Guide.active,ite_eq_right f,t.left]
  exact ⟨fun d => w.elim (fun a => a (E.initial _ d))
    (fun a => a (E.initial _ (by rw [t.right];exact d))),rfl⟩

def driven (D : Family F I U) (h i j k : I) :=
  if k = h then 0 else slope D.c (D.B k) i j / slope D.c (D.B h) i j

theorem Core.indirect (u : Core g color h) (e : g.point h = h) (n : D.c h = 0)
    (t : Twin R i j) (w : D.c i ≠ 0 ∨ D.c j ≠ 0)
    (d : slope D.c (D.B h) i j ≠ 0) :
    Held g color h (driven D h i j) := by
  refine ⟨u,e,?_⟩
  intro l r
  rw [driven]
  by_cases y : l = h
  · subst l;rw [ite_eq_left rfl,Guide.coeff,ite_eq_right (fun v => v.2 e.symm)]
  rw [ite_eq_right y,eq_div_iff d]
  obtain ⟨k,a,b,c⟩ := u.living e n t w
  have q : E.full (R.ofAxis l) := (E.same (g.group.mp (r.trans e.symm))).mpr u.live
  have z := g.clear (i:=l) (by rw [Guide.active,ite_eq_left q,r];exact y) b
    (fun m => c (m.symm.trans (r.trans e.symm)))
  rw [Guide.vec,r,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul] at z
  have m : (D.B l - g.coeff l • D.B h) ⬝ᵥ g.vec k = 0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact z
  have s := (u.det t b c a w _).mpr m
  simp only [slope,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at s ⊢
  linear_combination -s

end NR15.Petal
