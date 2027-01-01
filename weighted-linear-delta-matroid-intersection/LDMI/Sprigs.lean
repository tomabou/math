import LDMI.Post

/-! Internal witnesses with the normal form requirement factored out.
Only the even, paid minor is needed between pivot and repair. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {f : Frame V} {d : Dual V W} {x i j k h b : V} {P X Y G : Finset V}
set_option linter.unusedSectionVars false

def Dual.internal (d : Dual V W) (f : Frame V) (k : V) (G : Finset V) (x : V) :=
  (f.aux d.cuts ∩ d.inside k) ∪ G.erase x

def Sprigs (I : Problem V K W) (r : State V K W) :=
  ∀ k ∈ r.d.cuts, ∀ i ∈ r.d.reals I.f k, ∃ x ∈ ({i,I.f.mate i} : Finset V),
    ∃ G ⊆ r.d.reals I.f k, Paired I.f.mate G ∧ x ∈ G ∧
      r.d.Paid r.A (r.d.internal I.f k G x)

theorem Dual.internal_sub (sub : G ⊆ d.reals f k) : d.internal f k G x ⊆ d.inside k :=
  union_subset inter_subset_right ((erase_subset ..).trans (sub.trans inter_subset_right))

theorem Dual.internal_aux (hi : i ∈ f.aux d.cuts) (m : i ∈ d.inside k) :
    i ∈ d.internal f k G x := mem_union_left _ (mem_inter.mpr ⟨hi,m⟩)

theorem Lam.internal_eq (a : Lam I.f r.d) (hk : k ∈ r.d.cuts)
    (sub : G ⊆ r.d.reals I.f k) (mem : x ∈ G) :
    r.d.internal I.f k G x = (Site.inner k).sample r I.f (I.f.mate k) G x := by
  have nx := disjoint_right.mp (a.ok.aux_real a.bank) (Dual.mem_reals.mp (sub mem)).1
  have n : x ≠ I.f.mate k := fun e => nx (e.symm ▸ I.f.aux_tip hk)
  have off : x ∉ I.f.aux (r.d.below k) := fun e => nx (I.f.aux_mono (r.d.below_sub k) e)
  rw [Dual.internal,a.aux_inside hk,Site.sample,Site.labels_inner]
  grind

theorem Sprigs.stock (e : Sprigs I r) (g : Ordinary I r)
    (rich : ∀ k ∈ r.d.cuts, Rich I.f r.d k) : Stock I r := by
  intro k hk
  refine ⟨rich _ hk,?_⟩
  intro i hi
  obtain ⟨x,hx,G,sub,p,mem,h⟩ := e _ hk _ hi
  rw [g.lam.internal_eq hk sub mem] at h
  have a : Probe I r (.inner k) (I.f.mate k) G x :=
    ⟨Focus.of_inner g hk,mem_singleton_self _,sub,p,mem_union_left _ mem,h.1⟩
  exact ⟨_,hx,_,_,a.paid h⟩

theorem Stock.sprigs (e : Stock I r) (g : Ordinary I r) : Sprigs I r := by
  intro k hk i hi
  obtain ⟨x,hx,G,m,h⟩ := (e k hk).2.get hi
  refine ⟨x,hx,G,h.sub,h.pairs,m,?_⟩
  rw [g.lam.internal_eq hk h.sub m]
  exact h.paid

/-- Toggling a saturated group of pairs in a set with one erased
endpoint either keeps that endpoint or exchanges it with its mate. -/
theorem toggle_hole (a : f.Ok) (hx : x ∈ ({i,f.mate i} : Finset V))
    (sy : Y ⊆ X) (py : Paired f.mate Y) (sg : G ⊆ X)
    (pg : Paired f.mate G) (m : x ∈ G) :
    ∃ y ∈ ({i,f.mate i} : Finset V), ∃ H ⊆ X, Paired f.mate H ∧ y ∈ H ∧
      H.erase y = (G.erase x) ∆ Y := by
  have mx := pg.mem m
  have ne := pg.ne m
  have p := (pg.symmDiff py).union (pg.pair m)
  have h : (G ∆ Y) ∪ {x,f.mate x} ⊆ X := by grind
  by_cases q : x ∈ Y
  · have r := py.mem q
    have t : f.mate x ∈ ({i,f.mate i} : Finset V) := by
      rcases mem_insert.mp hx with h|h
      · simp [h]
      simp [mem_singleton.mp h,a.inv i]
    exact ⟨_,t,_,h,p,by simp,by grind⟩
  · have z : f.mate x ∉ Y := fun n => q (a.inv x ▸ py.mem n)
    exact ⟨_,hx,_,h,p,by simp,by grind⟩

end LDMI
