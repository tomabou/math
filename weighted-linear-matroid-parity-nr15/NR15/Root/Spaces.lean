import NR15.Root.Choices
import NR53.Shape

/-! Extract the reached spaces directly from the NR53 resolution:
one hyperplane for a full component and the hub line otherwise. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Classical
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {T : Finset U}
  {k l : H} {i j : I} {x y : I → F}

def scope (E : R.Resolution) (k : H) := univ.filter (fun i => E.together k (R.ofAxis i))

@[simp] theorem mem_scope : i ∈ scope E k ↔ E.together k (R.ofAxis i) := by simp [scope]

theorem inside_scope (E : R.Resolution) (k : H) : R.hub k ∈ scope E k := by
  rw [mem_scope,R.own]; exact E.eqv.refl _

def space (E : R.Resolution) (k : H) :=
  if E.full k then hyper (scope E k) (E.row k) else lone (R.hub k)

theorem outside (u : space E k x) (t : ¬E.together k (R.ofAxis i)) : x i = 0 := by
  unfold space at u
  split at u
  · exact u.1 i (mt mem_scope.mp t)
  exact u i (fun e => t (by rw [e,R.own]; exact E.eqv.refl _))

theorem whole (a : ¬E.dark k) (u : space E k x) : x ∈ R.W univ D.c := by
  rw [E.span]
  constructor
  · intro l f
    by_cases e : E.together k l
    · rw [space,ite_eq_left ((E.same e).mpr f)] at u
      rw [← E.agree e]
      exact u.2
    apply sum_eq_zero
    intro i _
    by_cases b : E.together k (R.ofAxis i)
    · rw [E.supported l i (fun g => e (E.eqv.trans b (E.eqv.symm g))),zero_mul]
    rw [outside u b,mul_zero]
  intro i n q
  by_cases e : E.together k (R.ofAxis i)
  · have d := E.singleton (E.eqv.symm e) n
    rw [d] at q n
    rw [space,ite_eq_right n] at u
    exact u _ (q.resolve_right a)
  exact outside u e

theorem distinct (d : ¬E.together k l) (r : ¬E.dark l)
    (u : space E k x) (v : space E l y) : x ⬝ᵥ D.B *ᵥ y = 0 := by
  have s := whole r v
  by_cases q : E.full k
  · have t := u
    rw [space,ite_eq_left q] at t
    exact E.separate q _ s
      (fun i e => outside v (fun z => d (E.eqv.trans e (E.eqv.symm z)))) x
      (fun i e => outside u e) t.2
  rw [space,ite_eq_right q] at u
  apply sum_eq_zero
  intro i _
  by_cases n : i = R.hub k
  · rw [n,E.pivot q _ s,mul_zero]
  rw [u i n,zero_mul]

theorem dark (e : E.dark (R.ofAxis j)) (r : ¬E.dark k) (u : space E k x) :
    D.B j ⬝ᵥ x = 0 := E.silent _ e _ (whole r u)

theorem open_full (n : NeutralFree D.B R.ofAxis R.hub) (e : E.full k) :
    Opens D.B (scope E k) (space E k) (Choice R.ofAxis R.hub) := by
  rw [space,ite_eq_left e]
  apply full D.form
  rintro z ⟨x,h,b⟩
  let U₀ := univ.filter (fun i => E.together k (R.tag i))
  have w : x ∈ R.W U₀ (E.row k) := (E.inside e x).mpr
    ⟨fun i m => h.1 _ (mt mem_scope.mp m),h.2⟩
  have g : ¬R.Blocks U₀ (E.row k) z := fun t => b (w _ t)
  unfold Blocks at g
  push Not at g
  obtain ⟨T,s,t⟩ := g
  refine ⟨Ports T,inferInstance,R.port T,?_,choices_of_ports (success_injective t),
    choice_singular n t,t⟩
  apply image_subset_iff.mpr
  rintro ⟨j,d⟩ _
  rw [mem_scope,owner]
  exact (mem_filter.mp (s j.property)).2

theorem open_all (n : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B)
    (E : R.Resolution) (k) :
    Opens D.B (scope E k) (space E k) (Choice R.ofAxis R.hub) := by
  by_cases e : E.full k
  · exact open_full n e
  rw [space,ite_eq_right e]
  have same (i) (hi : i ∈ scope E k) : R.ofAxis i = k :=
    (E.singleton (mem_scope.mp hi) e).symm
  apply narrow (fun i b j d => q _ _ ((same _ b).trans (same _ d).symm)) (inside_scope E k)
  exact fun i h ne => one_choice (R.own _) (same _ h) ne

end NR15.Root.Path
