import NR53.Codimension

/-! P.10. An external signal on a true hyperplane is a multiple
of its equation. This is also true for a component not yet touched. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs.Resolution
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} (E : R.Resolution)
  {x r : I → F} {k l : H}

def proportional (k : H) (r : I → F) :=
  ∃ d : F, d ≠ 0 ∧ ∀ i, E.together k (R.ofAxis i) → r i = d * E.row k i

theorem prop_change (p : E.together k l) (a : E.proportional k r) :
    E.proportional l r := by
  obtain ⟨d,b,u⟩ := a
  exact ⟨d,b,fun i e => by rw [← E.agree p,u i (E.eqv.trans p e)]⟩

theorem full_signal (h : E.full k) (p : ∀ x, E.onPart k x → E.row k ⬝ᵥ x = 0 → x ⬝ᵥ r = 0)
    {i : I} (a : E.together k (R.ofAxis i)) (e : r i ≠ 0) :
    E.proportional k r := by
  obtain ⟨j,q⟩ := dot_separates (E.nonzero h)
  have m (t) (v : E.together k (R.ofAxis t)) : r t = r j / E.row k j * E.row k t := by
    have b := p _ (E.diff_on v (E.atom q)) (E.diff_orth ..)
    rw [diff,sub_dotProduct,smul_dotProduct,smul_dotProduct,axis_dot,axis_dot,
      smul_eq_mul,smul_eq_mul,sub_eq_zero] at b
    field_simp
    rw [mul_comm (r t),b,mul_comm]
  refine ⟨_,?_,m⟩
  intro u
  exact e (by rw [m i a,u,zero_mul])

theorem on_off (a : E.onPart k x) (b : ¬E.together l k) : E.offPart l x :=
  fun i h => a i (fun m => b (E.eqv.trans h (E.eqv.symm m)))

theorem pivot_member (a : ¬E.full k) (b : ¬E.dark k) :
    axis F (R.hub k) ∈ R.W univ D.c := by
  apply (E.span _).mpr
  refine ⟨fun l f => ?_,?_⟩
  · rw [dot_axis]
    apply E.supported
    rw [R.own]
    exact fun q => a ((E.same q).mp f)
  · intro i _ e
    apply Pi.single_eq_of_ne
    intro h
    subst i
    rw [R.own] at e
    exact e.elim (fun n => n rfl) b

theorem pivot_input (a : ¬E.full k) : D.c (R.hub k) = 0 := by
  by_cases b : E.dark k
  · exact E.initial _ (by rw [R.own]; exact b)
  · simpa using E.source _ (E.pivot_member a b)

theorem collision (a : E.onPart k x) (m : x ∈ R.W univ D.c)
    {y : I → F} (b : E.onPart l y) (n : y ∈ R.W univ D.c)
    (p : x ⬝ᵥ D.B *ᵥ y ≠ 0) : E.full k ∧ E.together k l := by
  have t : E.full k := by
    by_contra d
    apply p
    apply sum_eq_zero
    intro i _
    by_cases q : E.together k (R.ofAxis i)
    · have e := E.singleton q d
      subst k
      by_cases u : i = R.hub (R.ofAxis i)
      · rw [show (D.B *ᵥ y) i = 0 from by
          exact (congrArg (D.B *ᵥ y) u).trans (E.pivot d _ n),mul_zero]
      · rw [((E.span _).mp m).2 i d (Or.inl u),zero_mul]
    · rw [a i q,zero_mul]
  exact ⟨t,by by_contra e; exact p (E.separate t y n (E.on_off b e) x a (((E.span _).mp m).1 _ t))⟩

end NR53.Skew.Hubs.Resolution
