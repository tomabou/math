import NR15.Tier.SxCourse
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


def slope (c v : I → F) (i j : I) := v i*c j - v j*c i

theorem slope_zero (c v : I → F) (w : c i ≠ 0 ∨ c j ≠ 0) (q : a ≠ 0 ∨ b ≠ 0)
    (z : a * c i + b * c j = 0) :
    slope c v i j = 0 ↔ a * v i + b * v j = 0 := by
  have e : a*slope c v i j = c j*(a*v i + b*v j) := by
    unfold slope
    linear_combination -v j*z
  have d : b*slope c v i j = -c i*(a*v i + b*v j) := by
    unfold slope
    linear_combination v i*z
  constructor
  · intro h
    rw [h,mul_zero] at e d
    rcases w with m|m
    · exact (mul_eq_zero.mp d.symm).resolve_left (neg_ne_zero.mpr m)
    exact (mul_eq_zero.mp e.symm).resolve_left m
  intro h
  rw [h,mul_zero] at e d
  rcases q with m|m
  · exact (mul_eq_zero.mp e).resolve_left m
  exact (mul_eq_zero.mp d).resolve_left m

theorem Core.two (u : Core g color h) (t : Twin R i j)
    (_a : g.active k) (e : g.point k ≠ g.point h) (v : R.ofAxis k = R.ofAxis i) :
    (g.vec k i ≠ 0 ∨ g.vec k j ≠ 0) ∧
    ∀ y, y ⬝ᵥ g.vec k = g.vec k i * y i + g.vec k j * y j := by
  constructor
  · rcases t.only _ v with rfl|rfl
    · left;rw [g.lead];exact one_ne_zero
    right;rw [g.lead];exact one_ne_zero
  intro y
  have eq : g.vec k = g.vec k i • axis F i + g.vec k j • axis F j := by
    ext l
    by_cases b : l = i
    · rw [b];simp [axis,t.diff]
    by_cases c : l = j
    · rw [c];simp [axis,t.diff.symm]
    have m := g.on_block k l (fun x => (t.only l ((u.solo _ e _ x).trans v)).elim b c)
    simp [m,axis,b,c]
  conv => lhs; rw [eq,dotProduct_add,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis]
  rfl

theorem Core.det (u : Core g color h) (t : Twin R i j)
    (a : g.active k) (e : g.point k ≠ g.point h) (v : R.ofAxis k = R.ofAxis i)
    (w : D.c i ≠ 0 ∨ D.c j ≠ 0) (y : I → F) :
    slope D.c y i j = 0 ↔ y ⬝ᵥ g.vec k = 0 := by
  obtain ⟨n,d⟩ := u.two t a e v
  have q := g.silence (.inl a)
  rw [d] at q
  rw [d]
  exact slope_zero _ _ w n q

end NR15.Petal
