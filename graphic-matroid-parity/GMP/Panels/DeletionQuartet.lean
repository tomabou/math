import GMP.Panels.DeletionPair

namespace GMP.Panels.Deficit

open GMP.Graphic UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {t : State V Bit} {D : Chart V}
  {U W X H : Finset V} {M N : Finset (V × V)} {x y z w : V}


def cutout (U H : Finset V) (z x y w : V) :=
  ((((H ∩ U).erase z).erase x).erase y) ∪ ((U \ H).erase w)

variable (full : Matches U M) (mz : z ∈ H ∩ U) (mx : x ∈ (H ∩ U).erase z)
  (my : y ∈ ((H ∩ U).erase z).erase x) (mw : w ∈ U \ H)
  (small : Matches (cutout U H z x y w) N)

omit [Fintype V] in
theorem sides (U H : Finset V) : Disjoint (H ∩ U) (U \ H) :=
  disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_inter.mp l).1

omit [Fintype V] in
theorem cutout_sides : Disjoint (((H ∩ U).erase z).erase x |>.erase y) ((U \ H).erase w) :=
  (sides U H).mono
    ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))) (erase_subset _ _)

omit [Fintype V] in
theorem cutout_sub : cutout U H z x y w ⊆ U := union_subset
  ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans inter_subset_right)))
  ((erase_subset _ _).trans sdiff_subset)

include full mz mx my mw small

theorem quartet_sum (f : V → ℤ) :
    endpointSum M f = endpointSum N f + f y + f x + f z + f w := by
  have decomp : H ∩ U ∪ U \ H = U := by ext; simp; tauto
  have part := sum_union (f := f) (sides U H)
  rw [decomp] at part
  rw [statistic full,statistic small,cutout,sum_union cutout_sides,part]
  have a := sum_erase_add _ f my
  have b := sum_erase_add _ f mx
  have c := sum_erase_add _ f mz
  have d := sum_erase_add _ f mw
  omega

theorem quartet (tight : D.Tight M) (pos : ∀ H ∈ D.cuts, 0 < D.weight H)
    (cut : H ∈ D.cuts) (pair : D.level z + D.level w = D.d)
    (feasible : ∀ e ∈ N, 0 ≤ D.slack e) :
    D.level x + D.level y < D.d := by
  have count := quartet_sum full mz mx my mw small (fun _ => 1)
  have eq := quartet_sum full mz mx my mw small D.level
  have hits := quartet_sum full mz mx my mw small (hit H)
  have a := difference tight feasible 2 (by omega)
  have mx' := (mem_inter.mp (mem_of_mem_erase mx)).1
  have my' := (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase my))).1
  simp only [hit,mx',my',(mem_inter.mp mz).1,(mem_sdiff.mp mw).2,↓reduceIte] at hits
  have b := rebate_lt tight pos full cutout_sub small cut (by rw [hits]; omega)
  omega

end GMP.Panels.Deficit
