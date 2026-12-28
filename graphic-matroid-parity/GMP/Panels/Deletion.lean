import GMP.Panels.PfRemainder

namespace GMP.Panels.Deficit

open GMP.Graphic UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {t : State V Bit} {D : Chart V}
  {U W X H : Finset V} {M N : Finset (V × V)} {x y z w : V}


def rebate (D : Chart V) (M : Finset (V × V)) :=
  ∑ H ∈ D.cuts, D.weight H * (∑ e ∈ M, inside H e)

omit [Fintype V] in
theorem total (D : Chart V) (M : Finset (V × V)) :
    ∑ e ∈ M, D.slack e =
      endpointSum M D.level - ((M.card : ℤ) * D.d - 2 * rebate D M) := by
  simp only [slack,deadline,endpointSum,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,rebate]
  congr 3
  rw [sum_comm]
  simp_rw [← mul_sum]

omit [Fintype V] in
theorem difference (tight : D.Tight M) (feasible : ∀ e ∈ N, 0 ≤ D.slack e)
    (len : ℤ) (count : endpointSum M (fun _ => 1) = endpointSum N (fun _ => 1) + 2*len) :
    endpointSum M D.level - endpointSum N D.level ≤
      len * D.d + 2 * (rebate D N - rebate D M) := by
  have a := total D M
  have b := total D N
  rw [sum_eq_zero tight.1] at a
  have f := sum_nonneg feasible
  have cards : (M.card : ℤ) = (N.card : ℤ) + len := by
    simp [endpointSum] at count
    omega
  rw [cards,add_mul] at a
  omega

theorem statistic (cover : Matches U M) (f : V → ℤ) :
    endpointSum M f = ∑ z ∈ U, f z := by
  unfold Matches at cover
  rw [← sum_degree]
  simpa only [cover] using sum_hit U f

end GMP.Panels.Deficit
