import UMP.FrozenExposure

/-!
# The price of an exposed matching inside a cut

A single unmatched position contributes its own level. All deeper
boundaries count that position as an exposure whenever it lies
inside the corresponding cut.
-/

namespace GMP.Panels

open UMP.Frozen Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Chart V} {S : Support V} {H K : Finset V} {z : V}
  {M : Finset (V × V)} {p e : V × V}

structure InnerPrice (D : Chart V) (S : Support V) (H : Finset V)
    (M : Finset (V × V)) (z : V) : Prop where
  admissible : D.Admissible S
  laminar : D.Laminar
  cut : H ∈ D.cuts
  present : z ∈ H ∩ S.vertices
  matching : Matches ((H ∩ S.vertices).erase z) M
  inside : ∀ e ∈ M, e.1 ∈ H ∧ e.2 ∈ H
  feasible : ∀ e ∈ M, 0 ≤ D.slack e

namespace InnerPrice

variable (h : InnerPrice D S H M z)

theorem cover (a : S.Covers) (f : V → ℤ) :
    (∑ x ∈ S.vertices, f x) =
      (∑ x ∈ S.singles, f x) + endpointSum S.real f + endpointSum S.dummy f := by
  rw [← sum_hit S.vertices,← sum_hit S.singles,← sum_degree,← sum_degree,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun x _ => by rw [← add_mul,← add_mul,a x])

include h

theorem statistic (hk : K ∈ D.cuts) (sub : K ⊆ H) (f : V → ℤ) :
    let g := fun x => hit K x * f x
    endpointSum M g + g z = endpointSum S.real g + endpointSum S.dummy g := by
  intro g
  have no : ∑ x ∈ S.singles, g x = 0 :=
    sum_eq_zero fun _ m => by simp [g,hit,h.admissible.outside _ hk _ m]
  have sum := cover h.admissible.cover g
  rw [no,zero_add] at sum
  have eq : ∑ x ∈ H ∩ S.vertices, g x = ∑ x ∈ S.vertices, g x := by
    refine sum_subset inter_subset_right (fun x hx no => ?_)
    have off : x ∉ K := fun m => no (mem_inter.mpr ⟨sub m,hx⟩)
    simp [g,hit,off]
  rw [← sum_degree,show degree M = hit ((H ∩ S.vertices).erase z) from funext h.matching,
    sum_hit,sum_erase_add _ _ h.present,eq,sum]

theorem counts (hk : K ∈ D.cuts) (sub : K ⊆ H) :
    2 * UMP.Frozen.count K M + boundary K M + hit K z =
      2 * (UMP.Frozen.count K S.real + UMP.Frozen.count K S.dummy) + 1 := by
  have a := h.statistic hk sub (fun _ => 1)
  simp only [mul_one] at a
  rw [endpoint_cut,endpoint_cut,endpoint_cut,
    boundary_zero (h.admissible.no_split K hk),h.admissible.one_split K hk] at a
  rw [count_eq,count_eq,count_eq]
  omega

theorem exact_count :
    UMP.Frozen.count H M = UMP.Frozen.count H S.real + UMP.Frozen.count H S.dummy := by
  have a := h.counts h.cut Subset.rfl
  have no : boundary H M = 0 := boundary_zero fun e m c =>
    c (iff_of_true (h.inside e m).1 (h.inside e m).2)
  rw [no,hit,ite_eq_left (mem_inter.mp h.present).1] at a
  omega

theorem below_count (hk : K ∈ D.cuts) (sub : K ⊆ H) :
    UMP.Frozen.count K M ≤ UMP.Frozen.count K S.real + UMP.Frozen.count K S.dummy := by
  have a := h.counts hk sub
  unfold boundary hit at a
  split at a <;> omega

theorem inter_count (hk : K ∈ D.cuts) :
    UMP.Frozen.count (H ∩ K) M ≤
      UMP.Frozen.count (H ∩ K) S.real + UMP.Frozen.count (H ∩ K) S.dummy := by
  by_cases non : (H ∩ K).Nonempty
  · obtain ⟨x,m⟩ := non
    rcases h.laminar H h.cut K hk x (mem_inter.mp m).1 (mem_inter.mp m).2 with l|r
    · rw [inter_eq_left.mpr l]
      exact h.exact_count.le
    · rw [inter_eq_right.mpr r]
      exact h.below_count hk r
  · simp [not_nonempty_iff_eq_empty.mp non,UMP.Frozen.count,UMP.Frozen.interior]

end InnerPrice
end GMP.Panels
