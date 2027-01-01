import FastLDMI.Execution.Tables.Supply
import FastLDMI.Execution.Tables.Grid
import FastLDMI.Algorithm

/-! # The same parameters supply the kernel certificates and the end-to-end bound -/

open Matrix Finset LDMI
namespace FastLDMI.CheckedTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Audit.MatrixLoops
open Audit.Coefficients (fee)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3800
set_option maxHeartbeats 310000

open Global.Finder Global.Spiral Global.Cache.SizePlan
variable {ε : ℝ}

/-- A condition on the finite parameters, without a choice of field,
dimensions or problem instance. -/
structure Installed (x : Parameters) : Prop where
  base : Family x.kernels
  grid : ∃ δ : ℝ, 0 < δ ∧ ∃ f, Series f δ ∧ ∀ N, Grid x.menu N (f N)
  ordinary : Search x.ordinary
  tied : Family x.tied

theorem installed (s : Scheme ε) (c : Search s.offer.ordinary) : Installed s.params :=
  ⟨family s.offer.frame.q.valid,
   ⟨s.slack,s.offer.frame.q.valid.positive,s.offer.frame.product,
     s.offer.frame.grid,fun N => grid_ok (s.offer.frame.grid_ok N)⟩,
   c,family s.offer.tied.valid⟩

theorem scheme (h : 0 < ε) : ∃ s : Scheme ε, Search s.offer.ordinary := by
  let e := min ε Spiral.room
  have p : 0 < e := lt_min h (by unfold Spiral.room; norm_num)
  obtain ⟨D,d,g⟩ := choose_degree p
  obtain ⟨o,m⟩ := with_tables (show 0 < e/8 by positivity)
  obtain ⟨B,l⟩ := cutoff o.frame.q d o.frame.base_grows (g.trans_le (min_le_right ..))
  obtain ⟨r,A,y⟩ := o.frame.q.common_ok _ d (o.frame.grows B)
  exact ⟨⟨h,e/8,o,D,d,g.trans_le (min_le_left ..),B,l,⟨r,A,y⟩⟩,m⟩

theorem choose (h : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Installed a.val ∧
      UniformCost.Fixed (compiled a) ε C := by
  obtain ⟨s,c⟩ := scheme h
  obtain ⟨v,k⟩ := specialize s BandInput.Swift.physicalReader
    BandInput.Swift.physicalReader_ok TS2.Plant.code TS2.Plant.valid
  exact ⟨⟨s.params,v⟩,s.bound,s.bound_pos,installed s c,k⟩

end
end FastLDMI.CheckedTables
