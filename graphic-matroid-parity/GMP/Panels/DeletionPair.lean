import GMP.Panels.DeletionSave

namespace GMP.Panels.Deficit

open GMP.Graphic UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {t : State V Bit} {D : Chart V}
  {U W X H : Finset V} {M N : Finset (V × V)} {x y z w : V}


theorem pair_sum (full : Matches U M) (mx : x ∈ U) (my : y ∈ U.erase x)
    (small : Matches ((U.erase x).erase y) N) (f : V → ℤ) :
    endpointSum M f = endpointSum N f + f y + f x := by
  rw [statistic full,statistic small,sum_erase_add _ _ my,sum_erase_add _ _ mx]

theorem pair (tight : D.Tight M) (pos : ∀ H ∈ D.cuts, 0 < D.weight H)
    (full : Matches U M) (mx : x ∈ U) (my : y ∈ U.erase x)
    (small : Matches ((U.erase x).erase y) N) (feasible : ∀ e ∈ N, 0 ≤ D.slack e) :
    D.level x + D.level y ≤ D.d := by
  have count := pair_sum full mx my small (fun _ => 1)
  have eq := pair_sum full mx my small D.level
  have a := difference tight feasible 1 (by omega)
  have b := rebate_le tight pos full ((erase_subset _ _).trans (erase_subset _ _)) small
  omega

end GMP.Panels.Deficit

