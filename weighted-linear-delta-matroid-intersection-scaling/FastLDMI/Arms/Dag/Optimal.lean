import FastLDMI.Arms.Dag.Clan

/-! # Recovering the largest support from a compressed test -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}

structure Opt (M : I → Col I K) (L : Finset I) (x y : Col I K) (w : Finset I) : Prop where
  live : w ⊆ L
  two : Two M w x y
  best : ∀ t ⊆ L, Two M t x y → Beats w t

omit [LinearOrder I] in
theorem Two.rev (a : Two M w x y) : Two M w y x :=
  fun _ m l k => a _ m k l

theorem Opt.rev (a : Opt M L x y w) : Opt M L y x w :=
  ⟨a.live,a.two.rev,fun _ m k => a.best _ m k.rev⟩

theorem Opt.lift (o : Ordered M) (c : Clan M A L s p) (r : A ⊆ L)
    (m : Ratio (L \ s) p x) (k : Ordinary A x) (g : Climb M s x t)
    (a : Opt M L p y w) : Opt M L x y (w ∪ t) := by
  have b := c.avoid o a.live a.two
  have e : w ⊆ L \ s := fun _ v => mem_sdiff.mpr ⟨a.live v,disjoint_left.mp b v⟩
  have l := (g.track o).sub
  refine ⟨union_subset a.live (l.trans (c.subset.trans r)),?_,?_⟩
  · exact (separate o (b.mono_right l) (fun _ v => (c.ratio _ (l v)).sub e)
      (m.sub e)).mpr ⟨a.two,c.internal o r e m k g⟩
  intro u n v
  obtain ⟨j,q⟩ := c.reduce o m n v
  have d := a.best _ (sdiff_subset.trans n) j
  have z : Disjoint t (u \ s) := disjoint_left.mpr
    fun _ k i => (mem_sdiff.mp i).2 (l k)
  simpa only [sdiff_union_inter] using d.union (g.best o q) (b.mono_right inter_subset_right) z

omit [LinearOrder I] in
theorem Two.side (a : Two M w x y) (c : x.f = z.f) (d : x.e = z.e)
    (e : ∀ i ∈ w, x.r i = z.r i) : Two M w z y := by
  intro u b f g
  exact a u b (by rwa [eval,c,d,support_dot b.1 e]) g

theorem Opt.change (a : Opt M L x y w)
    (b : ∀ t ⊆ L, Two M t x y ↔ Two M t z u) : Opt M L z u w :=
  ⟨a.live,(b _ a.live).mp a.two,fun _ n y => a.best _ n ((b _ n).mpr y)⟩

theorem Opt.ignore (o : Ordered M) (c : Clan M A L s p)
    (a : Opt M L x p w) (f : x.f = z.f) (e : x.e = z.e)
    (r : ∀ i ∈ L \ s, x.r i = z.r i) :
    Opt M L z p w := by
  refine a.change (fun t n => ⟨fun j => j.side f e ?_,fun j => j.side f.symm e.symm ?_⟩)
  · exact fun _ k => r _ (mem_sdiff.mpr ⟨n k,disjoint_left.mp (c.avoid o n j.rev) k⟩)
  exact fun _ k => (r _ (mem_sdiff.mpr ⟨n k,disjoint_left.mp (c.avoid o n j.rev) k⟩)).symm

structure Fade (M : I → Col I K) (L J : Finset I) : Prop where
  sub : J ⊆ L
  gone : ∀ i ∈ L, i ∉ J → M i = 0

omit [Fintype I] [LinearOrder I] in
theorem Fade.refl (M : I → Col I K) (L : Finset I) : Fade M L L :=
  ⟨Subset.rfl,fun _ h l => (l h).elim⟩

omit [Fintype I] [LinearOrder I] in
theorem Fade.trans (a : Fade M L J) (b : Fade M J s) : Fade M L s :=
  ⟨b.sub.trans a.sub,fun i k n => by
    by_cases p : i ∈ J
    · exact b.gone i p n
    exact a.gone i k p⟩

theorem Two.live (o : Ordered M) (d : Fade M L J) (n : w ⊆ L)
    (a : Two M w x y) : w ⊆ J := by
  intro i k
  by_contra z
  obtain ⟨u,_,b,_⟩ := a.solve o (fun _ => 1) 0 0
  have y := b i k
  rw [d.gone _ (n k) z,eval_zero] at y
  exact zero_ne_one y

theorem Opt.restore (o : Ordered M) (d : Fade M L J)
    (a : Opt M J x y w) : Opt M L x y w :=
  ⟨a.live.trans d.sub,a.two,fun _ l k => a.best _ (k.live o d l) k⟩

end FastLDMI.Arms.Dag
