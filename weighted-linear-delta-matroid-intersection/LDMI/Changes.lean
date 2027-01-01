import LDMI.Plateau

/-! Track only whether a tight contribution can have occurred. For
a modified column of a forward flower, a previously cleared entry in
the old parent row must become tight unless that row was modified too. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h b : V} {t T : Wood V} {A B : Stop I z}
  {P : Finset V} {D : V → Prop} {M : Mat V K}
set_option linter.unusedSectionVars false

namespace Graft
variable (g : Graft I r b x)
include g

theorem untouched_tight (li : i ∈ r.live I.f) (lj : j ∈ r.live I.f)
    (ni : ¬(i ∈ r.d.inside b ∧ r.d.Tight r.A x i))
    (nj : ¬(j ∈ r.d.inside b ∧ r.d.Tight r.A x j)) :
    r.d.Tight (r.graft b x).A i j ↔ r.d.Tight r.A i j := by
  by_cases u : i ∈ r.d.inside b
  · by_cases v : j ∈ r.d.inside b
    · exact g.inner_tight u v
    have e : r.d.Tight (r.graft b x).A j i ↔ r.d.Tight r.A j i := by
      by_contra h
      exact ni ⟨u,(g.cross_tight lj v u h).2⟩
    exact ⟨fun h => r.d.flip g.old.alt (e.mp (r.d.flip g.alt h)),
      fun h => r.d.flip g.alt (e.mpr (r.d.flip g.old.alt h))⟩
  by_cases v : j ∈ r.d.inside b
  · by_contra h
    exact nj ⟨v,(g.cross_tight li u v h).2⟩
  rw [Dual.Tight,Dual.Tight,Edge,g.outer u v]; rfl

theorem emerges (hi : i ∉ r.d.inside b) (hj : j ∈ r.d.inside b)
    (pi : r.d.Tight r.A i b) (pj : r.d.Tight r.A x j)
    (off : ¬ r.d.Tight r.A i j) : r.d.Tight (r.graft b x).A i j := by
  have u := pj.2
  rw [g.old.lam.bud_path g.cut g.outside hj] at u
  have eq : r.d.a i + r.d.a j = r.d.distance i j := by
    rw [g.old.lam.bud_path g.cut hi hj]; linarith only [pi.2,u,g.tight.2]
  have h : r.A i j = 0 := by_contra fun e => off ⟨e,eq⟩
  refine ⟨?_,eq⟩
  rw [Edge,g.cross hi hj,h,zero_sub,neg_ne_zero]
  exact div_ne_zero (mul_ne_zero pi.1 pj.1) g.tight.1

end Graft

namespace Stop
variable (a : Stop I z)

theorem interior (hk : k ∈ a.t.fwd) (hi : i ∈ a.r.d.inside k) : a.t.own i = k :=
  a.halt.body_own (Wood.mem_fwd.mp hk).1 hi

theorem parent_off (hk : k ∈ a.t.fwd) : a.t.par k ∉ a.r.d.inside k :=
  fun e => a.halt.par_out (Wood.mem_fwd.mp hk).1 (a.halt.inside_area (Wood.mem_fwd.mp hk).1 e)

theorem parent_on (hk : k ∈ a.t.fwd) : a.t.par k ∈ a.t.active :=
  (a.halt.parent _ (Wood.mem_fwd.mp hk).1).act

theorem parent_tight (hk : k ∈ a.t.fwd) :
    a.next.d.Tight a.next.A (a.t.par k) k := by
  obtain ⟨s,n⟩ := Wood.mem_fwd.mp hk
  have h := a.halt.parent k s
  have ent := h.entry
  rw [Wood.inlet_single n,mem_singleton] at ent
  have m : k ∈ a.t.enter a.r.d k := by simp [Wood.enter,n]
  exact (a.halt.remains h.act s m a.δ).mpr (by have q := h.edge; rwa [ent] at q)

theorem next_live (hi : i ∈ a.t.active) : i ∈ a.next.live I.f := a.halt.active_live hi

end Stop

structure Changes (a : Stop I z) (M : Mat V K) (P : Finset V) (D : V → Prop) : Prop where
  part : P ⊆ a.t.fwd
  touched : ∀ i, D i → ∃ k ∈ P, i ∈ a.r.d.inside k
  fixed : ∀ i ∈ a.next.live I.f, ∀ j ∈ a.next.live I.f, ¬D i → ¬D j →
    (a.next.d.Tight M i j ↔ a.next.d.Tight a.next.A i j)
  appears : ∀ k ∈ a.t.fwd, ∀ i ∈ a.r.d.inside k, D i → ¬ D (a.t.par k) →
    a.next.d.Tight M (a.t.par k) i

namespace Changes
variable (p : Changes A M P D)
include p

theorem body (hi : i ∈ A.r.d.inside k) (hk : k ∈ A.t.fwd) (d : D i) : k ∈ P := by
  obtain ⟨j,hj,h⟩ := p.touched i d
  rw [← A.interior hk hi,A.interior (p.part hj) h]; exact hj

theorem bud (hk : k ∈ A.t.fwd) : ¬D k := by
  intro h
  obtain ⟨j,hj,m⟩ := p.touched k h
  exact (Site.mem_top.mp (A.halt.seen (Wood.mem_fwd.mp hk).1)).2 _
    (A.halt.label (Wood.mem_fwd.mp (p.part hj)).1) m

theorem advance (clear : Cleared A.r A.t) (fresh : b ∉ P) (hb : b ∈ A.t.fwd)
    (g : Graft I {A.next with A := M} b x) :
    Changes A (({A.next with A := M} : State V K W).graft b x).A (insert b P)
      (fun i => D i ∨ i ∈ A.r.d.inside b ∧ A.next.d.Tight M x i) := by
  refine ⟨insert_subset hb p.part,?_,?_,?_⟩
  · rintro i (d|⟨m,_⟩)
    · obtain ⟨j,hj,e⟩ := p.touched i d
      exact ⟨j,mem_insert_of_mem hj,e⟩
    exact ⟨b,mem_insert_self ..,m⟩
  · intro i li j lj n m
    obtain ⟨n0,n1⟩ := not_or.mp n
    obtain ⟨m0,m1⟩ := not_or.mp m
    exact (g.untouched_tight li lj n1 m1).trans (p.fixed i li j lj n0 m0)
  intro k hk i hi d u
  obtain ⟨np,nq⟩ := not_or.mp u
  have pa := A.next_live (A.parent_on hk)
  have li : i ∈ A.next.live I.f := A.halt.toOrdinary.body (A.halt.cut (Wood.mem_fwd.mp hk).1) hi
  rcases d with m|⟨e,d⟩
  · have ni : i ∉ A.r.d.inside b := fun he => fresh (p.body he hb m)
    exact (g.untouched_tight pa li nq (fun h => ni h.1)).mpr (p.appears k hk i hi m np)
  have eq := (A.interior hk hi).symm.trans (A.interior hb e)
  subst k
  have old : ¬D i := fun h => fresh (p.body hi hb h)
  have lb : b ∈ A.next.live I.f := A.halt.bud_live (A.halt.cut (Wood.mem_fwd.mp hb).1)
  have edge := (p.fixed _ pa _ lb np (p.bud hb)).mpr (A.parent_tight hb)
  exact g.emerges (A.parent_off hb) hi edge d (fun h =>
    ((p.fixed _ pa _ li np old).mp h).1 (clear b hb i hi))

end Changes

theorem edits_changes (e : Edits I A.next M P) (sub : P ⊆ A.t.fwd) (clear : Cleared A.r A.t) :
    ∃ D, Changes A M P D := by
  induction e with
  | start => exact ⟨fun _ => False,empty_subset _,by simp,fun _ _ _ _ _ _ => Iff.rfl,by simp⟩
  | step _ n g ih =>
    obtain ⟨D,p⟩ := ih (fun _ h => sub (mem_insert_of_mem h))
    exact ⟨_,p.advance clear n (sub (mem_insert_self ..)) g⟩

end LDMI
