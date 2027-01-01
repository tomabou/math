import FastLDMI.Arms.Dag.Private

/-! # Branch on use of the last contacting transit position -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}

def Last (L : Finset I) (x y : Col I K) (i : I) :=
  i ∈ L ∧ (x.r i ≠ 0 ∨ y.r i ≠ 0) ∧ ∀ j ∈ L, (x.r j ≠ 0 ∨ y.r j ≠ 0) → j ≤ i

def Quiet (L : Finset I) (x y : Col I K) := ∀ j ∈ L, x.r j = 0 ∧ y.r j = 0

omit [Fintype I] in
theorem choose_last (L : Finset I) (x y : Col I K) :
    Quiet L x y ∨ ∃ i, Last L x y i := by
  classical
  let s := L.filter (fun i => x.r i ≠ 0 ∨ y.r i ≠ 0)
  by_cases m : s.Nonempty
  · obtain ⟨a,b⟩ := mem_filter.mp (max'_mem s m)
    exact Or.inr ⟨_,a,b,fun j y v => le_max' _ _ (mem_filter.mpr ⟨y,v⟩)⟩
  left
  intro j n
  by_contra! k
  exact m ⟨_,mem_filter.mpr ⟨n,or_iff_not_imp_left.mpr (fun z => k (not_not.mp z))⟩⟩

theorem Two.height (o : Ordered M) (l : w ⊆ L) (m : Two M w x y)
    (bound : ∀ j ∈ L, (x.r j ≠ 0 ∨ y.r j ≠ 0) → j < i) : Top w i := by
  by_cases n : w.Nonempty
  · obtain ⟨j,t,rfl,v⟩ := nonempty_last n
    have k := bound j (l (mem_insert_self _ _)) ((peel o v).mp m).1
    intro u p
    rcases mem_insert.mp p with z|z
    · rwa [z]
    exact (v _ z).trans k
  rw [not_nonempty_iff_eq_empty.mp n]
  simp [Top]

theorem Opt.empty (o : Ordered M) (l : Quiet L x y)
    (m : x.f*y.e-y.f*x.e ≠ 0) : Opt M L x y ∅ := by
  refine ⟨empty_subset _,two_empty.mpr m,?_⟩
  intro w p v
  by_cases n : w.Nonempty
  · obtain ⟨j,t,rfl,u⟩ := nonempty_last n
    have z := l j (p (mem_insert_self _ _))
    exact (((peel o u).mp v).1.elim (fun c => c z.1) (fun c => c z.2)).elim
  rw [not_nonempty_iff_eq_empty.mp n];exact Beats.refl _

theorem peel_first (o : Ordered M) (m : Top w i) (n : x.r i ≠ 0)
    (z : y.r i = 0) : Two M (insert i w) x y ↔ Two M w (M i) y := by
  rw [peel o m]
  have eq (v : Col I K) : v.eval (x.exit y i) = 0 ↔ v.eval y = 0 := by
    rw [eval_exit,z,zero_mul,sub_zero,mul_eq_zero]; simp [n]
  simp [Two,n,eq]

theorem Opt.pick (o : Ordered M) (l : Last L x y i) (n : x.r i ≠ 0)
    (z : y.r i = 0) (a : Opt M L (M i) y w) :
    Opt M L x y (insert i w) := by
  have u := a.two.height o a.live (i := i) (fun j m e => by
    rcases e with p|p
    · exact o.low _ _ p
    exact lt_of_le_of_ne (l.2.2 _ m (.inr p)) (fun k => p (k.symm ▸ z)))
  refine ⟨insert_subset l.1 a.live,(peel_first o u n z).mpr a.two,?_⟩
  intro v m e
  by_cases k : v.Nonempty
  · obtain ⟨j,t,rfl,h⟩ := nonempty_last k
    have b := l.2.2 j (m (mem_insert_self _ _)) ((peel o h).mp e).1
    rcases b.eq_or_lt with rfl|d
    · exact (a.best _ ((subset_insert _ _).trans m)
        ((peel_first o h n z).mp e)).add u.out
    apply Beats.latest
    intro j q
    rcases mem_insert.mp q with p|p
    · rw [p];exact d
    exact (h _ p).trans d
  rw [not_nonempty_iff_eq_empty.mp k];exact Beats.sub (empty_subset _)

end FastLDMI.Arms.Dag
