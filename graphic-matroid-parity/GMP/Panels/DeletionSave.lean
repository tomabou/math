import GMP.Panels.Deletion

namespace GMP.Panels.Deficit

open GMP.Graphic UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {t : State V Bit} {D : Chart V}
  {U W X H : Finset V} {M N : Finset (V × V)} {x y z w : V}


variable (tight : D.Tight M) (pos : ∀ H ∈ D.cuts, 0 < D.weight H)
  (full : Matches U M) (sub : W ⊆ U) (small : Matches W N)

include tight pos full sub small

theorem discount (H : Finset V) (cut : H ∈ D.cuts) :
    D.weight H * (∑ e ∈ N, inside H e) ≤ D.weight H * (∑ e ∈ M, inside H e) := by
  apply mul_le_mul_of_nonneg_left _ (pos _ cut).le
  have ge : endpointSum N (hit H) ≤ endpointSum M (hit H) := by
    rw [statistic full,statistic small]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by unfold hit; split <;> omega
  rw [endpoint_cut, endpoint_cut,tight.2 _ cut] at ge
  have nn : 0 ≤ boundary H N := by unfold boundary; omega
  omega

theorem rebate_le : rebate D N ≤ rebate D M :=
  sum_le_sum (discount tight pos full sub small)

theorem rebate_lt (cut : H ∈ D.cuts)
    (loss : endpointSum N (hit H) + 2 ≤ endpointSum M (hit H)) : rebate D N < rebate D M := by
  apply sum_lt_sum (discount tight pos full sub small)
  refine ⟨H,cut,mul_lt_mul_of_pos_left ?_ (pos _ cut)⟩
  rw [endpoint_cut,endpoint_cut,tight.2 _ cut] at loss
  have nn : 0 ≤ boundary H N := by unfold boundary; omega
  omega

end GMP.Panels.Deficit
