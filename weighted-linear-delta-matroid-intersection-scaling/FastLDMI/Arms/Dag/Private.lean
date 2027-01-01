import FastLDMI.Arms.Dag.Scaffold

/-! # One unreachable column: an ordinary path and at most one
second-source-only position -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}

omit [Fintype I] in
theorem Base.special_ratio (b : Base M A L) (j : i ∈ L \ A) :
    Ratio A (second I K) (M i) :=
  Ratio.second (b.special i (mem_sdiff.mp j).1 (mem_sdiff.mp j).2).unreachable

theorem private_track (b : Base M A L) (n : w ⊆ L) (a : ¬Ordinary A x)
    (p : Two M w x y) :
    Track M A y (w ∩ A) ∧ Track M (L \ A) x (w \ A) := by
  have z := sdiff_subset_sdiff n (Subset.rfl (s := A))
  have f : ∀ i ∈ L \ A, Ratio (w ∩ A) (second I K) (M i) :=
    fun _ l => (b.special_ratio l).sub inter_subset_right
  have d : Disjoint (w ∩ A) (w \ A) := disjoint_left.mpr
    fun _ y k => (mem_sdiff.mp k).2 (mem_inter.mp y).2
  have g := (Ratio.second a).sub (t := w ∩ A) inter_subset_right
  obtain ⟨u,e⟩ := (separate b.upper d (fun _ l => f _ (z l)) g).mp
    (by rwa [union_comm,sdiff_union_inter])
  exact ⟨second_track b inter_subset_right u,e.track b.upper z g f⟩

omit [LinearOrder I] in
theorem private_empty (a : ¬Ordinary A x) (h : x.e ≠ 0)
    (m : s ⊆ A) : Interior M s ∅ (second I K) x := by
  intro u v k l f e _ g
  have z : v = 0 := Col.ext f e (funext fun i => l i (notMem_empty _))
  have r : u.r ⬝ᵥ x.r = 0 := (support_dot (k.mono m) (unreachable.mp a).2).trans
    (dotProduct_zero _)
  rw [z,zero_eval,add_zero,eval,(unreachable.mp a).1,mul_zero,zero_add,r,add_zero] at g
  exact ⟨by rw [(pure_second I K).eval,(mul_eq_zero.mp g).resolve_right h,zero_mul],z⟩

theorem private_opt (b : Base M A L) (a : ¬Ordinary A x) (m : Ordinary A y)
    (g : Climb M A y t) (q : Climb M (L \ A) x w)
    (v : Interior M t w (second I K) x) : Opt M L x y (t ∪ w) := by
  have u := (g.track b.upper).sub
  have z := (q.track b.upper).sub
  have d : Disjoint t (L \ A) := disjoint_left.mpr
    fun _ n h => (mem_sdiff.mp h).2 (u n)
  refine ⟨union_subset (u.trans b.sub) (z.trans sdiff_subset),?_,?_⟩
  · exact (separate b.upper (d.mono_right z) (fun _ k => (b.special_ratio (z k)).sub u)
      ((Ratio.second a).sub u)).mpr ⟨g.normal b m,v⟩
  intro r n j
  obtain ⟨h,k⟩ := private_track b n a j
  have o : Disjoint (L \ A) (r ∩ A) := disjoint_left.mpr
    fun _ c e => (mem_sdiff.mp c).2 (mem_inter.mp e).2
  have x := (g.best b.upper h).union (q.best b.upper k)
    (d.mono_right (sdiff_subset_sdiff n Subset.rfl)) (o.mono_left z)
  rwa [union_comm (r ∩ A),sdiff_union_inter] at x

theorem private_direct (b : Base M A L) (a : ¬Ordinary A x) (m : Ordinary A y)
    (g : Climb M A y t) (z : ∀ i ∈ L \ A, x.r i = 0)
    (e : x.e ≠ 0) : Opt M L x y t := by
  simpa using private_opt b a m g (.stop z) (private_empty a e (g.track b.upper).sub)

theorem private_one (b : Base M A L) (a : ¬Ordinary A x) (m : Ordinary A y)
    (g : Climb M A y t) (n : High (L \ A) x i)
    (e : (M i).e ≠ 0) : Opt M L x y (insert i t) := by
  have h := (g.track b.upper).sub
  have z := b.special i (mem_sdiff.mp n.1).1 (mem_sdiff.mp n.1).2
  have k : Interior M t (insert i ∅) (second I K) x := by
    rw [Interior.peel b.upper (by simp [Top]) ((Ratio.second a).sub h)]
    exact ⟨n.2.1,private_empty z.unreachable e h⟩
  simpa using private_opt b a m g (.step n (.stop (fun _ _ => z.2 _))) k

end FastLDMI.Arms.Dag
