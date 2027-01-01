import FastLDMI.TS2.Virtual.Triangle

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

def pairs (R : Trace V) (S : Finset V) := S ∪ S.image R.target

namespace Chain
variable (c : Chain R S i) (w : R.Ordered E)
include c w

theorem split : Disjoint S (S.image R.target) := by
  rw [disjoint_left]
  intro j a v
  obtain ⟨k,b,rfl⟩ := mem_image.mp v
  exact c.distinct w a b rfl

theorem legs : ∃ T, Distinct E.hub T ∧ spread E.hub T = pairs R S := by
  let g := fun j => if E.hub j = j then R.target j else j
  have p (j : V) (v : j ∈ S) : E.hub (g j) = E.hub j := by
    unfold g;split
    · exact w.assigned j (c.alive _ v)
    rfl
  have q (j : V) (v : j ∈ S) (k : V) :
      (g j = k ∨ E.hub j = k) ↔ j = k ∨ R.target j = k := by
    unfold g;split
    · rename_i z;rw [z,or_comm]
    rename_i z
    rw [(w.cell _ (c.alive _ v)).resolve_left z]
  refine ⟨S.image g,(distinct_iff ..).mpr ⟨?_,?_⟩,?_⟩
  · intro i a j b
    obtain ⟨k,t,rfl⟩ := mem_image.mp a
    obtain ⟨r,d,rfl⟩ := mem_image.mp b
    rw [p _ t,p _ d]
    exact fun e => congrArg g (c.alone w t d e)
  · intro i a b
    obtain ⟨k,t,rfl⟩ := mem_image.mp a
    obtain ⟨r,d,e⟩ := mem_image.mp b
    rw [p _ t] at e
    have y := p r d
    rw [e] at y
    have z : r = k := c.alone w d t (y.symm.trans (show E.hub (E.hub k) = E.hub k from ?_))
    · subst r
      unfold g at e
      split at e
      · rename_i x;rw [x] at e;exact c.distinct w t t e.symm
      exact (by assumption : E.hub k ≠ k) e.symm
    rcases w.cell _ (c.alive _ t) with m|m
    · exact congrArg E.hub m
    rw [m]
    exact (w.assigned _ (c.alive _ t)).trans m
  ext k
  rw [spread_mem,pairs,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨j,v,rfl⟩|⟨j,v,rfl⟩)
    · obtain ⟨l,r,rfl⟩ := mem_image.mp v
      rw [p l r]
      rcases (q l r _).mp (.inr rfl) with z|z
      · exact Or.inl (z ▸ r)
      exact Or.inr ⟨_,r,z⟩
    rcases (q j v _).mp (.inl rfl) with z|z
    · exact Or.inl (z ▸ v)
    exact Or.inr ⟨_,v,z⟩
  intro h
  obtain ⟨j,v,z⟩ : ∃ j ∈ S, j = k ∨ R.target j = k := by
    rcases h with v|⟨j,v,z⟩
    · exact ⟨k,v,.inl rfl⟩
    exact ⟨j,v,.inr z⟩
  rcases (q j v k).mpr z with r|r
  · exact Or.inr ⟨_,v,r⟩
  exact Or.inl ⟨_,mem_image_of_mem g v,(p j v).trans r⟩

end Chain

end Virtual

end
end FastLDMI.TS2
