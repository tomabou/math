import LDMI.Colors

/-! Prefixes of the zero-price expansion loop. A positive maximal
flower protects its entire subtree, including zero-price descendants. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V}
set_option linter.unusedSectionVars false

inductive Peeling (I : Problem V K W) (z : Site V) :
    State V K W → State V K W → Prop
  | refl {r : State V K W} (f : Focus I r z) : Peeling I z r r
  | snoc {r s : State V K W} {b : V} (p : Peeling I z r s) (e : Unwrap I s z b) :
      Peeling I z r (s.expand I.f b)

theorem Unwrap.strict (e : Unwrap I r z b) :
    z.labels (r.expand I.f b) ⊂ z.labels r := by
  rw [e.labels]
  exact erase_ssubset (z.top_sub r e.maximal)

theorem Unwrap.running (e : Unwrap I r z b) (h : z.running r) :
    z.running (r.expand I.f b) := by cases z <;> exact h

namespace Peeling
variable (p : Peeling I z r R)
include p

theorem before : Focus I r z := by induction p with
  | refl f => exact f
  | snoc _ _ ih => exact ih
theorem after : Focus I R z := by cases p with
  | refl f => exact f
  | snoc _ e => exact e.result

theorem labels : z.labels R ⊆ z.labels r := by induction p with
  | refl => exact Subset.refl _
  | snoc _ e ih => exact e.strict.1.trans ih

theorem eq (u : z.labels R = z.labels r) : R = r := by
  cases p with
  | refl => rfl
  | snoc p e => exact False.elim (e.strict.2 (p.labels.trans u.symm.subset))

theorem req : R.S = r.S := by induction p with
  | refl => rfl
  | snoc _ _ ih => exact ih

theorem inside (hk : k ∈ z.labels R) : R.d.inside k = r.d.inside k := by
  induction p with
  | refl => rfl
  | snoc _ e ih => exact (e.still hk).inside.trans (ih (e.strict.1 hk))

theorem price (k : V) : R.d.q k = r.d.q k := by induction p with
  | refl => rfl
  | snoc _ _ ih => exact ih

theorem marked (hi : i ∈ R.live I.f) (m : Marked I r z i) : Marked I R z i := by
  induction p with
  | refl => exact m
  | snoc _ e ih =>
    obtain ⟨s,G,h⟩ := ih (e.was hi)
    exact ⟨s,G,e.enlarge.shrink h hi⟩

theorem top (hk : k ∈ z.top r) (l : k ∈ z.labels R) : k ∈ z.top R := by
  apply Site.mem_top.mpr
  refine ⟨l,fun j hj => ?_⟩
  rw [p.inside hj]
  exact (Site.mem_top.mp hk).2 _ (p.labels hj)

theorem survive (hk : k ∈ z.labels r) (pos : 0 < r.d.q k) : k ∈ z.labels R := by
  induction p with
  | refl => exact hk
  | snoc p e ih =>
    rw [e.labels]
    exact mem_erase.mpr ⟨fun eq => pos.ne' (by rw [← p.price,eq]; exact e.zero),ih⟩

theorem down (hk : k ∈ z.labels R) (hh : h ∈ z.labels r) (u : h ∈ r.d.bag k) :
    h ∈ z.labels R := by
  rcases Dual.mem_bag.mp u with eq|u
  · rwa [eq]
  induction p with
  | refl => exact hh
  | snoc p e ih =>
    have m := e.strict.1 hk
    rw [e.labels]
    refine mem_erase.mpr ⟨?_,ih m⟩
    intro eq
    exact (Site.mem_top.mp e.maximal).2 _ m (by rw [p.inside m,← eq]; exact u)

theorem clean (h : ∀ k ∈ z.top r, 0 < r.d.q k) : R = r := by
  apply p.eq
  refine Subset.antisymm p.labels (fun i hi => ?_)
  obtain ⟨k,hk,e⟩ := p.before.lam.covered (z.label_sub _) hi
  exact p.down (p.survive (z.top_sub _ hk) (h _ hk)) hi (e (r.d.center i))

end Peeling

/-- Consecutive dual updates within a region. This relation makes no
assumption on the number of such updates. -/
def Follows {I : Problem V K W} {z : Site V} (A B : Stop I z) :=
  z.running A.next ∧ ∃ r t, Peeling I z A.next r ∧ Stages I z r t B.r B.t ∧
    t.seen = ∅ ∧ t.guide = A.t.guide

end LDMI
