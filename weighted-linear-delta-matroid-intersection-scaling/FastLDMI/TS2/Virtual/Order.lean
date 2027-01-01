import FastLDMI.TS2.Virtual.Chain

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Virtual

open Gliding Scan Polar.Port
open Star (unitVec unit_dot dot_unit)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {E : Scan.Data V K} {R : Trace V} {i j k h : V}
    {S T : Finset V} {u f g x : V → K} {a b : K}

namespace Chain
variable (c : Chain R S i) (w : R.Ordered E)
include c w

theorem link (u : j ∈ S) : R.rank (R.via j) < R.stamp j :=
  w.earlier _ (c.alive _ u) _ (c.alive _ u) rfl

theorem later (u : j ∈ S) (v : k ∈ S) (e : j ≠ k) :
    R.stamp j < R.stamp k ∨ R.stamp k < R.stamp j :=
  lt_or_gt_of_ne fun h => e (w.unique _ _ (c.alive _ u) h)

theorem locate (u : j ∈ S) (v : j ≠ i) : R.stamp j < R.stamp i :=
  (c.later w u c.tip v).resolve_right (not_lt.mpr (c.latest _ u))

theorem alone (u : j ∈ S) (v : k ∈ S) (p : E.hub j = E.hub k) : j = k := by
  by_contra n
  rcases c.later w u v n with r|r
  · exact (w.earlier _ (c.alive _ v) _ (c.alive _ u) p).not_ge (c.order _ u _ v r)
  exact (w.earlier _ (c.alive _ u) _ (c.alive _ v) p.symm).not_ge (c.order _ v _ u r)

theorem target (u : j ∈ S) (v : k ∈ S) (p : R.target j = R.target k) : j = k := by
  apply c.alone w u v
  rw [←w.assigned _ (c.alive _ u),←w.assigned _ (c.alive _ v),p]

theorem distinct (u : j ∈ S) (v : k ∈ S) : j ≠ R.target k := by
  intro h
  exact w.passive k (c.alive _ v) (h ▸ c.alive _ u)

theorem diag (u : j ∈ S) : Trace.row E (R.target j) (R.via j) ≠ 0 :=
  (w.links j (c.alive _ u)).2.1

theorem early (u : j ∈ S) {r : Option V} (p : 0 < R.rank r)
    (e : R.rank r < R.rank (R.via j)) : Trace.row E (R.target j) r = 0 :=
  by_contra fun n => e.not_ge ((w.links j (c.alive _ u)).2.2 _ p n)

theorem via_older (u : j ∈ S) (v : k ∈ S) (p : R.via j = some k) :
    R.stamp k < R.stamp j := by
  have e := c.link w u
  rwa [p,Trace.rank] at e

theorem unique (u : j ∈ S) (v : k ∈ S) (p : R.rank (R.via j) = R.rank (R.via k)) :
    j = k := by
  by_contra n
  rcases c.later w u v n with r|r
  · exact (c.link w u).not_ge ((c.order _ u _ v r).trans p.ge)
  exact (c.link w v).not_ge ((c.order _ v _ u r).trans p.le)

theorem first : ∃ j ∈ S, R.via j = none := by
  obtain ⟨j,m,k⟩ := exists_min_image S R.stamp ⟨i,c.tip⟩
  refine ⟨j,m,?_⟩
  cases a : R.via j with
  | none => rfl
  | some l =>
    have b := c.via _ m _ a
    exact ((c.via_older w m b a).not_ge (k _ b)).elim

end Chain

end Virtual

end
end FastLDMI.TS2
