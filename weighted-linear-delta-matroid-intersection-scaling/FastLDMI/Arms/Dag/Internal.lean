import FastLDMI.Arms.Dag.Climb

/-! # The internal square has exactly one starting row -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w : Finset I} {i j : I}

theorem Interior.peel (o : Ordered M) (n : Top w i) (d₀ : Ratio s p x) :
    Interior M s (insert i w) p x ↔ x.r i ≠ 0 ∧ Interior M s w p (M i) := by
  constructor
  · intro m
    have b : x.r i ≠ 0 := by
      intro z
      have y := m 0 ((0 : Col I K).plus i 1) (zero_on _) ((zero_on w).plus _ _) rfl rfl
        (fun j u => by
          have d : j ≤ i := (mem_insert.mp u).elim le_of_eq (fun t => (n _ t).le)
          rw [plus_eval,o j i d];simp)
        (by rw [plus_eval,z];simp)
      exact one_ne_zero (plus_ne (zero_on w) n.out y.2).2
    refine ⟨b,?_⟩
    intro a c l r f e q h
    let d := -(a.eval x + c.eval x) / x.r i
    have z := m a (c.plus i d) l (r.plus _ _) f e
      (fun j y => by
        rw [plus_eval]
        rcases mem_insert.mp y with g|g
        · rw [g,o _ _ le_rfl,mul_zero,add_zero,h]
        rw [o _ _ (n j g).le,mul_zero,add_zero,q j g])
      (by rw [plus_eval,← add_assoc,div_mul_cancel₀ _ b,add_neg_cancel])
    exact ⟨z.1,(plus_ne r n.out z.2).1⟩
  rintro ⟨b,m⟩ a v l r f e q k
  obtain ⟨c,h,u⟩ := r.cut
  rw [u] at f e q k
  have z (j) (y : j ∈ insert i w) (p : j ≤ i) : a.eval (M j) + c.eval (M j) = 0 := by
    have d := q _ y
    rwa [plus_eval,o _ _ p,mul_zero,add_zero] at d
  obtain ⟨y₁,y₂⟩ := m a c l h f e
    (fun _ y => z _ (mem_insert_of_mem y) (n _ y).le) (z i (mem_insert_self _ _) le_rfl)
  exact ⟨y₁,by
    have h : v.r i = 0 := by
      rw [plus_eval,y₂,zero_eval,zero_add] at k
      rw [d₀.kill l y₁,zero_add] at k
      exact (mul_eq_zero.mp k).resolve_right b
    rw [h,plus_zero,y₂] at u; exact u⟩

theorem Interior.track (o : Ordered M) (m : Interior M s w p x) (n : w ⊆ t)
    (d : Ratio s p x) (l : ∀ j ∈ t, Ratio s p (M j)) :
    Track M t x w := by
  induction w using Finset.strongInductionOn generalizing x with
  | _ w ih =>
    by_cases a : w.Nonempty
    · obtain ⟨i,u,rfl,g⟩ := nonempty_last a
      obtain ⟨q,v⟩ := (Interior.peel o g d).mp m
      exact .step (n (mem_insert_self _ _)) q g
        (ih _ (ssubset_insert g.out) v ((subset_insert _ _).trans n) (l _ (n (mem_insert_self _ _))))
    rw [not_nonempty_iff_eq_empty.mp a];exact .stop

end FastLDMI.Arms.Dag
