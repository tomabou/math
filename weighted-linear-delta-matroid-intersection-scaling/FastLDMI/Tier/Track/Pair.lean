import FastLDMI.Tier.Service.Status

/-! # Non-scalar equality responses at a positive branch

In the leading plane a scalar response is the vertical coordinate plane.
All other responses have a chart on exactly two coordinates. No choice
of generators or normalization is required for this criterion.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

def Armed (P : Rep V K) := ¬ Same P (graph ∅ 0)

def Active (T : Polar.Table V K) (J : Finset V) := ∃ P, T.Exact J P ∧ Armed P

theorem armed_iff : Armed P ↔ ¬ Same P (graph ∅ 0) := Iff.rfl

theorem Armed.witness (z : Armed P) (s : Plane P) :
    ∃ u i, On P u ∧ pos u i ≠ 0 := by
  by_contra x
  apply z
  symm
  apply Same.eq_of_on s (coord_plane ∅)
  intro u h
  exact coord_on.mpr ⟨fun i _ => by by_contra c; exact x ⟨u,i,h,c⟩,by simp⟩

theorem shows_nonzero (w : Shows P J) (a : i ∈ J) :
    ∃ u, On P u ∧ pos u i ≠ 0 := by
  have t := Same.norm w
  rw [w.norm_graph] at t
  refine ⟨_,t.of_on ⟨Star.unitVec K i,rfl⟩,?_⟩
  rw [graph_vec]
  simp [pos,put,a,Star.delta]

theorem Armed.covary (z : Armed P) (s : Same P R) : Armed R :=
  fun h => z (s.trans h)

theorem vertical (a : Same P (graph ∅ 0)) (x : On P u) : pos u = 0 :=
  funext fun i => (coord_on.mp ((a.on_iff _).mp x)).1 i (notMem_empty _)

theorem Armed.of_pos (a : On P u) (n : pos u i ≠ 0) : Armed P :=
  fun e => n (congrFun (vertical e a) i)

theorem arm_at (z : Ray h v P) (a : On P u) (n : pos u i ≠ 0) (d : i ≠ h) :
    v i ≠ 0 := by
  intro q
  obtain ⟨c,t⟩ := z.narrow _ a
  have b := congrFun t i
  apply n
  simpa [X,top,flat,Polar.spot,d,q,pos] using b

theorem Armed.arm (z : Armed P) (s : Plane P) (e : Ray h v P) :
    ∃ i, i ≠ h ∧ v i ≠ 0 := by
  obtain ⟨u,i,a,b⟩ := z.witness s
  by_cases d : i = h
  · subst i
    by_contra y
    have t (i : V) (p : i ≠ h) : v i = 0 := by by_contra n; exact y ⟨_,p,n⟩
    have w : v h ≠ 0 := by
      intro g
      exact e.ne (funext fun i => by by_cases d : i = h; exact d.symm ▸ g; exact t i d)
    have k := e.perpendicular s a
    rw [dotProduct,sum_eq_single h] at k
    · apply b
      simpa [Y,bot,flat,other,Polar.spot,pos] using (mul_eq_zero.mp k).resolve_left w
    · intro i _ n
      rw [t _ n,zero_mul]
    · simp
  exact ⟨_,d,arm_at e a b d⟩

theorem pattern_show (s : Plane P) (e : Ray h v P) (n : v i ≠ 0) :
    Shows P (pattern i h) := by
  have a : Tests P h (Star.unitVec K i) := by
    rw [e.tests]
    simpa [Star.unitVec] using n
  exact a.single s e.line (bot_put ..) (by rwa [X,top_put])

theorem pattern_eq (d : i ≠ h) : pattern i h = {i,h} := by
  ext j
  simp only [pattern,mem_symmDiff,mem_singleton,mem_insert]
  grind

theorem Armed.top (z : Armed P) (s : Plane P) (e : Ray h v P) :
    ∃ u, On P u ∧ pos u h ≠ 0 := by
  obtain ⟨i,d,n⟩ := z.arm s e
  exact shows_nonzero (pattern_show s e n) (by simp [pattern_eq d])


end
end FastLDMI.Tier.Track
