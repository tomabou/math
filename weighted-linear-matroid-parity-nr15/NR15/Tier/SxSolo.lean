import NR15.Tier.SxListen
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}


def Solo (g : Guide E) (i : I) :=
  ∀ r, E.together (R.ofAxis i) r → r = R.ofAxis i

theorem Twin.old_pin (t : Twin R i j) (v : E.Visible) (pref : Prefer g)
    (e : Solo g i) (f : E.full (R.ofAxis i)) :
    g.point i = i := by
  by_cases q : E.row (R.ofAxis i) i ≠ 0
  · rw [Guide.point,pref _ f e (by rw [t.left];exact q),t.left]
  have r : g.coeff i = 0 := by
    rw [Guide.coeff]
    split
    · rw [not_ne_iff.mp q,zero_div]
    rfl
  have p : g.point i = j := by
    have z := e _ (g.at_center i f)
    exact (t.only _ z).resolve_left (fun a => q (by simpa only [← show i = g.pin (R.ofAxis i) from a.symm] using g.atPin f))
  have a : g.active i := by rw [Guide.active,ite_eq_left f,p];exact t.diff
  have w : g.vec i = axis F i := by rw [Guide.vec,r,zero_smul,sub_zero]
  have c := g.silence (.inl a)
  rw [w,dot_axis] at c
  exfalso
  apply (soundless_pivot (g:=g) t v).mp _ f
  refine ⟨c,fun k y => ?_⟩
  rw [← axis_dot (D.B *ᵥ g.vec k) i,← w]
  by_cases h : g.point i = g.point k
  · have z := e _ (g.group.mp h)
    have m : k = i := (t.only _ z).resolve_right (fun q => by
      rw [Guide.active,ite_eq_left ((E.same (g.group.mp h)).mp f),← h,p] at y
      exact y q)
    rw [m]
    exact D.form _
  exact g.clear a y h

theorem Twin.solo_hush (t : Twin R i j) (v : E.Visible) (pref : Prefer g)
    (e : Solo g i) (f : E.full (R.ofAxis i)) :
    Hush g i j (-(g.coeff j)) 1 := by
  have p : g.point j = i := by rw [Guide.point,t.right];exact t.old_pin v pref e f
  have a : g.active j := by
    rw [Guide.active,ite_eq_left (by rw [t.right];exact f),p]; exact t.diff.symm
  have u : g.vec j = axis F j - g.coeff j • axis F i := by rw [Guide.vec,p]
  have c := g.silence (.inl a)
  rw [u,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul] at c
  refine ⟨by rw [one_mul,neg_mul,add_comm,← sub_eq_add_neg];exact c,?_⟩
  intro k y
  have z : g.vec j ⬝ᵥ D.B *ᵥ g.vec k = 0 := by
    by_cases h : g.point j = g.point k
    · have l : g.point i = g.point k := (t.old_pin v pref e f).trans (p.symm.trans h)
      have d := e _ (g.group.mp l)
      have m : k = j := (t.only _ d).resolve_left (fun q => by
        rw [Guide.active,ite_eq_left ((E.same (g.group.mp h)).mp (by rw [t.right];exact f)),
          ← h,p] at y
        exact y q)
      rw [m]; exact D.form _
    exact g.clear a y h
  rw [u,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul] at z
  rw [one_mul,neg_mul,add_comm,← sub_eq_add_neg]
  exact z

end NR15.Petal
