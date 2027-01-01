import FastLDMI.TS2.Virtual.Order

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

theorem right (p : ∀ j ∈ S, ∑ k ∈ S, x k * Trace.row E (R.target k) (R.via j) = 0) :
    ∀ j ∈ S, x j = 0 := by
  classical
  intro j h
  by_contra n
  obtain ⟨k,m,t⟩ := exists_min_image (S.filter (fun k => x k ≠ 0))
    (fun k => R.rank (R.via k)) ⟨j,mem_filter.mpr ⟨h,n⟩⟩
  obtain ⟨u,z⟩ := mem_filter.mp m
  have d := p k u
  rw [sum_eq_single_of_mem k u] at d
  · exact mul_ne_zero z (c.diag w u) d
  intro l a b
  by_cases r : x l = 0
  · rw [r,zero_mul]
  have v := lt_of_le_of_ne (t _ (mem_filter.mpr ⟨a,r⟩))
    (fun q => b (c.unique w u a q).symm)
  rw [c.early w a (w.links _ (c.alive _ u)).1 v,mul_zero]

theorem left (p : ∀ j ∈ S, ∑ k ∈ S, x k * Trace.row E (R.target j) (some k) =
    a * E.c (R.target j)) (z : x i = 0) : (∀ j ∈ S, x j = 0) ∧ a = 0 := by
  classical
  have q : ∀ j ∈ S, x j = 0 := by
    intro j h
    by_contra n
    obtain ⟨k,m,t⟩ := exists_max_image (S.filter (fun k => x k ≠ 0))
      R.stamp ⟨j,mem_filter.mpr ⟨h,n⟩⟩
    obtain ⟨u,d⟩ := mem_filter.mp m
    obtain ⟨j',v,e⟩ := c.covers k u (by rintro rfl;contradiction)
    have r := p j' v
    have p₀ : R.rank none < R.rank (R.via j') := by
      rw [e]; exact w.real k (c.alive _ u)
    have zer : E.c (R.target j') = 0 := c.early w v (by exact Nat.one_pos) p₀
    rw [zer,mul_zero,sum_eq_single_of_mem k u,← e] at r
    · exact mul_ne_zero d (c.diag w v) r
    intro l g b
    by_cases y : x l = 0
    · rw [y,zero_mul]
    have l' : R.rank (some l) < R.rank (R.via j') := by
      rw [e]
      exact lt_of_le_of_ne (t l (mem_filter.mpr ⟨g,y⟩)) fun w' =>
        b (w.unique _ _ (c.alive _ g) w')
    rw [c.early w v (show 0 < R.rank (some l) from c.alive _ g) l',mul_zero]
  obtain ⟨j,h,r⟩ := c.first w
  have n := c.diag w h
  rw [r,Trace.row] at n
  have t := p j h
  rw [sum_eq_zero (fun k u => by rw [q _ u,zero_mul])] at t
  exact ⟨q,(mul_eq_zero.mp t.symm).resolve_right n⟩

end Chain

end Virtual

end
end FastLDMI.TS2
