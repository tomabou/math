import FastLDMI.Arms.Origin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Extending a failed response test to the full local hyperplane

The codomain can be a vector space over the base field. We use this
when the failed tests live in a polynomial ring.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X A : Site V K} {L M P R : List (Site V K)}

structure Packet (h : V → V) (s t : Finset V) : Prop where
  sub : t ⊆ s
  whole : Whole h t
  nonempty : t.Nonempty

theorem Packet.broken (p : Packet h s t) (c : Clean h B s) : Broken B t :=
  c.broken p.sub p.whole p.nonempty

theorem Packet.inside (p : Packet h X.zone t) (c : Clean h B X.zone) :
    X.inside (echo B t X.normal) :=
  Site.Active.inside p.sub ((p.broken c).flat _)

theorem probe_exists (l : (V → K) →ₗ[K] K) :
    ∃ r, ∀ x, l x = r ⬝ᵥ x := by
  refine ⟨fun i => l (Star.unitVec K i),fun x => ?_⟩
  have k : x = ∑ i, x i • Star.unitVec K i := by
    ext i
    simp [Finset.sum_apply,Star.unitVec,Pi.single_apply]
  calc
    l x = l (∑ i, x i • Star.unitVec K i) := congrArg l k
    _ = _ := by
      rw [map_sum,dotProduct]
      exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem extend_cover {T : Type} [AddCommGroup T] [Module K T]
    (c : Clean h B s) (d : ∀ r, ¬X.off r → hit h B s f r)
    (l : (V → K) →ₗ[K] T) (p : ∀ t, Packet h s t → l (echo B t f) = 0)
    (x : V → K) (v : X.inside x) : l x = 0 := by
  by_contra n
  obtain ⟨a,y⟩ := Module.Projective.exists_dual_ne_zero K n
  obtain ⟨r,w⟩ := probe_exists (a.comp l)
  have z : ¬X.off r := fun g => y ((w x).trans (g.silent v))
  obtain ⟨t,u,q,e⟩ := d _ z
  have j : Packet h s t := ⟨u,q,nonempty_of_test e⟩
  apply ((j.broken c).signal _ _).mp e
  rw [← w,LinearMap.comp_apply,p _ j,map_zero]

end FastLDMI.Arms
