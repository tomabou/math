import NR15.Tier.SxMode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


theorem Core.coeffZero (u : Core g color h)
    (e : color (g.point i) ≠ color i) : g.coeff i = 0 := by
  have m : g.point i ≠ i := fun q => e (congrArg color q)
  by_contra y
  exact e (u.parallel _ _ (by simp [Guide.vec,axis,m,y]))

theorem Core.direct (u : Core g color h) (z : D.c h ≠ 0)
    (a : g.point h ≠ h → color (g.point h) ≠ color h) :
    Held g color h (fun i => if i = h then 0 else D.c i / D.c h) := by
  have p : g.point h = h := by
    by_contra q
    have m : g.active h := by rw [Guide.active,ite_eq_left u.live];exact Ne.symm q
    have s := g.silence (.inl m)
    rw [Guide.vec,u.coeffZero (a q),zero_smul,sub_zero,dot_axis] at s
    exact z s
  refine ⟨u,p,?_⟩
  intro i t
  by_cases m : i = h
  · subst i
    rw [ite_eq_left rfl,Guide.coeff,ite_eq_right (fun v => v.2 p.symm)]
  have y : E.full (R.ofAxis i) := (E.same (g.group.mp (t.trans p.symm))).mpr u.live
  have b := g.silence (.inl (show g.active i by rw [Guide.active,ite_eq_left y,t];exact m))
  rw [Guide.vec,t,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul] at b
  rw [ite_eq_right m,eq_div_iff z]
  exact (sub_eq_zero.mp b).symm

theorem Core.out (u : Core g color h) (a : g.active i) (e : g.point i ≠ g.point h)
    (w : R.ofAxis j = R.ofAxis i) : color j = false := by
  apply Bool.eq_false_iff.mpr
  intro y
  have d : ¬E.dark (R.ofAxis j) := by rw [w];exact fun b => g.still b a
  exact e (congrArg g.pin (w.symm.trans (u.black _ y d)))

theorem Core.bright (u : Core g color h) (e : g.point h = h) (w : color h = false)
    (m : InCore R h i) (p : i ≠ h) : D.c h ≠ 0 := by
  have l : g.point i = h := (congrArg g.pin (show R.ofAxis i = R.ofAxis h from m)).trans e
  have f : E.full (R.ofAxis i) := by rw [show R.ofAxis i = R.ofAxis h from m];exact u.live
  have z := incoming g (show g.active i by rw [Guide.active,ite_eq_left f,l];exact p) f
  rw [l] at z
  rcases z with a|⟨j,a,y,t⟩
  · exact a
  exact (t (u.white w (u.out a (by rw [e];exact y.symm) rfl))).elim

end NR15.Petal
