import FastLDMI.Blocking.Pipe.Tier.WideRevise

/-! A diagonal refresh on the retained physical part, with no outstanding correction upon return. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

namespace Diagonal
variable {z : Slots}
  {table : Wall.Data z.area.levels z.area.capacity K} {pkt : Physical.Packet K z.area.capacity}

theorem update (v : Budget z θ C) (e : Curve.Balanced z.area)
    (b : 0 < pkt.size) (h : pkt.size ≤ z.area.capacity)
    (d : Wall.height table 0) (l : Mosaic.Layout z.area.side z.area.levels z.area.capacity)
    (sheet : Sheet z.area.capacity) (R S : Finset (Fin z.area.capacity)) :
    (Change.post θ l 0 table sheet R S pkt).cost ≤ 6500*z.grantOne C pkt.size := by
  have j := Slots.thick v.royalties.toCapacity e
  have y := revise v.inner v.quick b h j d l
    (Matrix.of (Change.left sheet R pkt)) (Matrix.of (Change.right sheet R S pkt))
  have u := Nat.le_mul_of_pos_right z.area.capacity b
  have t := ((Nat.le_mul_of_pos_right z.area.capacity (Slots.small_pos v.royalties.toCapacity e)).trans j)
  have w := (Nat.mul_le_mul_right pkt.size t).trans (Nat.le_mul_of_pos_left _ v.outer.charge)
  have p := v.outer.positive
  unfold Slots.grantOne
  simp only [Change.post,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,fetch1,pass1,
    store1,produce,returnArgs,test1,arith1]
  ring_nf at w y u ⊢
  omega

end Diagonal

end Wide

end
end FastLDMI.Blocking.Tree.Tier
