import FastLDMI.Arms.Dag.Peel

/-! # The row equations on a successful diagram always have a solution -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v : Col I K} {s t : Finset I} {i j : I}

omit [LinearOrder I] in
theorem two_empty : Two M ∅ x y ↔ x.f*y.e-y.f*x.e ≠ 0 := by
  constructor
  · intro a b
    have p := a ⟨x.e,-x.f,0⟩ ⟨fun _ _ => rfl,by simp⟩
      (by simp [eval,mul_comm]) (by simp [eval];linear_combination -b)
    have q := a ⟨y.e,-y.f,0⟩ ⟨fun _ _ => rfl,by simp⟩
      (by simp [eval];linear_combination b) (by simp [eval,mul_comm])
    have r : x.f = 0 := neg_eq_zero.mp (congrArg Col.e p)
    have k : y.f = 0 := neg_eq_zero.mp (congrArg Col.e q)
    have w := a ⟨1,0,0⟩ ⟨fun _ _ => rfl,by simp⟩
      (by simp [eval,r]) (by simp [eval,k])
    exact one_ne_zero (congrArg Col.f w)
  intro n v h b c
  have r : v.r = 0 := funext fun i => h.1 i (notMem_empty _)
  simp only [eval,r,zero_dotProduct,add_zero] at b c
  have f : v.f = 0 := by
    apply (mul_eq_zero.mp (show v.f * (x.f*y.e-y.f*x.e) = 0 from ?_)).resolve_right n
    linear_combination y.e * b - x.e * c
  have e : v.e = 0 := by
    apply (mul_eq_zero.mp (show v.e * (x.f*y.e-y.f*x.e) = 0 from ?_)).resolve_right n
    linear_combination x.f * c - y.f * b
  exact Col.ext f e r

omit [Fintype I] in
theorem nonempty_last (n : s.Nonempty) : ∃ i t, s = insert i t ∧ Top t i := by
  let i := s.max' n
  refine ⟨i,s.erase i,(insert_erase (max'_mem _ n)).symm,fun j h => ?_⟩
  obtain ⟨a,b⟩ := mem_erase.mp h
  exact lt_of_le_of_ne (le_max' _ _ b) a

theorem Two.solve (o : Ordered M) (m : Two M s x y) (g : I → K) (a b : K) :
    ∃ u : Col I K, u.on s ∧ (∀ i ∈ s, u.eval (M i) = g i) ∧
      u.eval x = a ∧ u.eval y = b := by
  induction s using Finset.strongInductionOn generalizing x y a b with
  | _ s ih =>
    by_cases n : s.Nonempty
    · obtain ⟨i,t,rfl,z⟩ := nonempty_last n
      obtain ⟨p,k⟩ := (peel o z).mp m
      obtain ⟨u,e,w,q,j⟩ := ih t (ssubset_insert z.out) k (g i) (x.r i*b-y.r i*a)
      obtain ⟨c,l,r⟩ := dock p j
      refine ⟨_,e.plus _ _,?_,l,r⟩
      intro j m
      rcases mem_insert.mp m with h|h
      · rw [h,plus_eval,q,o _ _ le_rfl,mul_zero,add_zero]
      rw [plus_eval,w j h,o _ _ (z _ h).le,mul_zero,add_zero]
    rw [not_nonempty_iff_eq_empty.mp n] at m ⊢
    have d := two_empty.mp m
    refine ⟨⟨(a*y.e-b*x.e)/(x.f*y.e-y.f*x.e),
        (x.f*b-y.f*a)/(x.f*y.e-y.f*x.e),0⟩,fun _ _ => rfl,by simp,?_,?_⟩ <;>
      simp only [eval,zero_dotProduct,add_zero] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff d] <;> ring

end FastLDMI.Arms.Dag
