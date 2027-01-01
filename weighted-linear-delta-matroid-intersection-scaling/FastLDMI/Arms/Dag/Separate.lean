import FastLDMI.Arms.Dag.Ratio

/-! # Direct product of a two-column test and an internal path -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w : Finset I} {i j : I}

omit [Fintype I] [LinearOrder I] in
theorem sum_split (d : Disjoint s w) (a : u.on s) (b : v.on w)
    (f : v.f = 0) (e : v.e = 0) (z : u.sum v = 0) : u = 0 ∧ v = 0 := by
  have l : u.r + v.r = 0 := congrArg Col.r z
  have r : v.r = 0 := by
    apply disjoint_zero d _ b
    intro i m
    have h : u.r i + v.r i = 0 := congrFun l i
    rwa [a i m,zero_add] at h
  have k := Col.ext (y := 0) f e r
  rw [k] at z
  exact ⟨by simpa [Col.sum,show (0 : Col I K).f = 0 from rfl,
    show (0 : Col I K).e = 0 from rfl,show (0 : Col I K).r = 0 from rfl] using z,k⟩

theorem separate (o : Ordered M) (d : Disjoint s w) (m : ∀ i ∈ w, Ratio s p (M i))
    (k : Ratio s p x) :
    Two M (s ∪ w) x y ↔ Two M s p y ∧ Interior M s w p x := by
  constructor
  · intro a
    have t : Two M s p y := by
      intro u b f e
      refine a u ⟨b.1.mono subset_union_left,?_⟩ (k.kill b.1 f) e
      intro i n
      exact (mem_union.mp n).elim (b.2 i) (fun z => (m i z).kill b.1 f)
    refine ⟨t,fun u v l r f e q g => ?_⟩
    obtain ⟨z,n,b,c,h⟩ := t.solve o (fun i => -v.eval (M i)) (u.eval p) (-v.eval y)
    have z₁ : Through M (s ∪ w) (z.sum v) := by
      refine ⟨sum_on n r,fun i g => ?_⟩
      rw [sum_eval]
      rcases mem_union.mp g with j|j
      · rw [b i j,neg_add_cancel]
      rw [(m _ j).transfer n l c,q _ j]
    have z₂ := a _ z₁ (by rw [sum_eval,k.transfer n l c,g])
      (by rw [sum_eval,h,neg_add_cancel])
    obtain ⟨p₁,p₂⟩ := sum_split d n r f e z₂
    exact ⟨by rw [← c,p₁,zero_eval],p₂⟩
  rintro ⟨t,a⟩ u b f e
  obtain ⟨v,z,n,r,l,g,q⟩ := Col.split b.1 d
  rw [q,sum_eval] at f
  obtain ⟨p₁,p₂⟩ := a _ _ n r l g (fun i j => by
    rw [← sum_eval,← q]; exact b.2 i (mem_union_right _ j)) f
  have u₁ : u = v := by
    apply Col.ext
    · rw [q];exact add_eq_left.mpr l
    · rw [q];exact add_eq_left.mpr g
    rw [q,p₂];exact add_zero v.r
  rw [u₁] at b e ⊢
  exact t _ ⟨n,fun _ j => b.2 _ (mem_union_left _ j)⟩ p₁ e

end FastLDMI.Arms.Dag
