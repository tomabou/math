import FastLDMI.Polar.Chart

/-!
# Extremal projections

At an extremal projection, all graph entries respect the weights.
The converse uses all determinant terms and requires no search over
subsets. This certificate is stable under arbitrary filtered maps.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {J D : Finset V} {q r : V → ℤ} {w : ℤ} {A : Matrix V V K}

theorem scale_switch (q : V → ℤ) (J D : Finset V) (i : V) :
    scale q (J ∆ D) i = scale q J i - 2 * (if i ∈ D then scale q J i else 0) := by
  by_cases p : i ∈ J <;> by_cases t : i ∈ D <;>
    simp [scale,price,spot,mem_symmDiff,p,t] <;> omega

theorem score_switch (q : V → ℤ) (J D : Finset V) :
    score q (J ∆ D) = score q J - 2 * cost (scale q J) D := by
  simp only [score,scale_switch q J D,sum_sub_distrib,← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter,cost]

theorem via_parts (J : Finset V)
    (up : Respects (scale q J) r (upper J P)) (down : Respects (-scale q J) r (lower J P)) :
    Respects (price q) r P := by
  intro u j e
  have t (i : V) (g : u = spot J i) : price q u ≤ r j := by
    subst u
    exact up (i := i) (j := j) e
  have b (i : V) (g : u = other J i) : price q u ≤ r j := by
    subst u
    rw [← Function.comp_apply (f := price q) (g := other J),price_other]
    exact down e
  rcases u with i|i <;> by_cases h : i ∈ J
  · exact t i (by simp [spot,h])
  · exact b i (by simp [spot,other,h])
  · exact b i (by simp [spot,other,h])
  · exact t i (by simp [spot,h])

def Under (P : Rep V K) (q : V → ℤ) (w : ℤ) := ∀ D, Shows P D → score q D ≤ w

structure Peak (P : Rep V K) (q : V → ℤ) (J : Finset V) : Prop where
  showAt : Shows P J
  bound : Under P q (score q J)

theorem Plane.peak (p : Plane P) (q : V → ℤ) : ∃ J, Peak P q J := by
  classical
  obtain ⟨D,x⟩ := p.chart
  let F := univ.filter (Shows P)
  have h : F.Nonempty := ⟨D,mem_filter.mpr ⟨mem_univ _,x⟩⟩
  obtain ⟨J,t,g⟩ := exists_max_image F (score q) h
  exact ⟨J,(mem_filter.mp t).2,fun i f => g i (mem_filter.mpr ⟨mem_univ _,f⟩)⟩

theorem Respects.bound (h : Respects (price q) r P) : Under P q (∑ i, r i) := by
  intro D e
  exact term_le (h.rows (spot D)) (A := upper D P) (IsUnit.ne_zero e)

namespace Peak
variable (g : Peak P q J)
include g

theorem allowed (p : Plane P) : Respects (-scale q J) (scale q J) (slope P J) := by
  intro i j e
  have a := g.showAt.alt p
  have t := (g.showAt.exchange {i,j}).mpr ((reg_two a).mpr e)
  have l := g.bound _ t
  rw [score_switch,cost,sum_pair (a.ne e)] at l
  rw [Pi.neg_apply]; omega

theorem filtered (p : Plane P) :
    Respects (price q) (scale q J) (norm P J) := by
  apply via_parts J
  · rw [g.showAt.norm_upper]; exact Respects.one _
  · exact g.allowed p

omit g in
theorem of_allowed (e : Shows P J) (h : Respects (-scale q J) (scale q J) (slope P J)) :
    Peak P q J := by
  have r : Respects (price q) (scale q J) (norm P J) := by
    apply via_parts J _ h
    rw [e.norm_upper]; exact Respects.one _
  exact ⟨e,fun i g => r.bound i ((e.norm_iff i).mpr g)⟩

end Peak
end
end FastLDMI.Polar
