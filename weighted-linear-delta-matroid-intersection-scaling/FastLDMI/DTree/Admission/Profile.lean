import FastLDMI.DTree.Admission.Price
import FastLDMI.Tier.Panel.Profile

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open MM Tier Tier.Service Tier.Traverse Scaling Arms.Dag
namespace Admission

variable {g₀ : MM.Kernels} {ε S T' C D : ℝ} {n m N M u γ : ℕ} {policy : Policy}

/-! # Growth of the common coefficient -/

open Envelope

def multiplier (C D ε : ℝ) :=
  (400000000000001:ℝ) * (2+(Blocking.AxisPivot.rate C D ε+1)) + Panel.multiplier C D ε

theorem profile (real : MM.Realizes g₀ ε S T' C D) (p : 0 < N) :
    Profile (price C D ε N) N 2 (multiplier C D ε) ε := by
  have x := real.positive.le
  have r := (Profile.fixed 1 N).plus (Profile.ceil p (Blocking.AxisPivot.rate_pos real).le x) p
  have f := ((Profile.fixed 400000000000000 N).times r p).times ((Profile.bit N).power 2) p
  have c := Panel.profile real.schur.pos.le real.menu.pos.le x p
  have q := f.plus c p
  norm_num [price,reserve,multiplier,TimeSplit.factor,max_eq_right x] at q ⊢
  exact q

end Admission

end
end FastLDMI.DTree
