import FastLDMI.Arms.Dag.Rows

/-! # Eliminate the latest selected row using the two target columns -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v : Col I K} {s t : Finset I} {i j : I}

omit [Fintype I] in
theorem Top.out (m : Top s i) : i ∉ s := fun n => (lt_irrefl i) (m i n)

theorem Through.put (o : Ordered M) (m : Top s i) (n : Through M s u)
    (d : u.eval (M i) = 0) (a : K) : Through M (insert i s) (u.plus i a) := by
  refine ⟨n.1.plus _ _,?_⟩
  intro j r
  rcases mem_insert.mp r with h|h
  · rw [h,plus_eval,d,o _ _ le_rfl,mul_zero,zero_add]
  rw [plus_eval,n.2 j h,o _ _ (m _ h).le,mul_zero,zero_add]

theorem Through.take (o : Ordered M) (m : Top s i) (n : Through M (insert i s) u) :
    ∃ v : Col I K, Through M s v ∧ v.eval (M i) = 0 ∧ u = v.plus i (u.r i) := by
  obtain ⟨v,l,e⟩ := n.1.cut
  have f (j) (b : j ∈ insert i s) (c : j ≤ i) := by
    have z := n.2 j b
    rw [e,plus_eval,o j i c,mul_zero,add_zero] at z
    exact z
  exact ⟨v,⟨l,fun j k => f _ (mem_insert_of_mem k) (m _ k).le⟩,
    f i (mem_insert_self _ _) le_rfl,e⟩

theorem dock (n : x.r i ≠ 0 ∨ y.r i ≠ 0) {a b : K}
    (z : u.eval (x.exit y i) = x.r i * b - y.r i * a) :
    ∃ c, (u.plus i c).eval x = a ∧ (u.plus i c).eval y = b := by
  rw [eval_exit] at z
  rcases n with m|m
  · refine ⟨(a-u.eval x)/x.r i,?_,?_⟩
    · rw [plus_eval,div_mul_cancel₀ _ m];ring
    rw [plus_eval];field_simp;linear_combination z
  refine ⟨(b-u.eval y)/y.r i,?_,?_⟩
  · rw [plus_eval];field_simp;linear_combination -z
  rw [plus_eval,div_mul_cancel₀ _ m];ring

theorem peel (o : Ordered M) (m : Top s i) :
    Two M (insert i s) x y ↔ (x.r i ≠ 0 ∨ y.r i ≠ 0) ∧
      Two M s (M i) (x.exit y i) := by
  constructor
  · intro e
    have p : x.r i ≠ 0 ∨ y.r i ≠ 0 := by
      by_contra! z
      have v : Through M s 0 := ⟨zero_on _,by simp⟩
      have w := e _ (v.put o m (zero_eval _) 1)
        (by rw [plus_eval,zero_eval,z.1,mul_zero,zero_add])
        (by rw [plus_eval,zero_eval,z.2,mul_zero,zero_add])
      exact one_ne_zero (plus_ne v.1 m.out w).2
    refine ⟨p,fun v h a b => ?_⟩
    obtain ⟨c,z,w⟩ := dock (a := 0) (b := 0) (u := v) p (by simpa using b)
    exact (plus_ne h.1 m.out (e _ (h.put o m a c) z w)).1
  rintro ⟨r,e⟩ a h l d
  obtain ⟨v,n,w,k⟩ := h.take o m
  rw [k,plus_eval] at l d
  have z := e v n w (by
    rw [eval_exit]
    linear_combination x.r i * d - y.r i * l)
  rw [z,zero_eval,zero_add] at l d
  have y : a.r i = 0 := r.elim (mul_eq_zero.mp l).resolve_right (mul_eq_zero.mp d).resolve_right
  rw [y,plus_zero,z] at k;exact k

end FastLDMI.Arms.Dag
