import FastLDMI.Blocking.Pipe.Tier.WideGeometry

/-! Direct version of the clipped correction.  Its width enters linearly even when the aggregate rank exceeds a square root. -/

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

theorem revise {w : Wall.Data L N K}
    (v : Permit θ n q C) (u : Sharp θ N a C)
    (b : 0 < k) (h : k ≤ N) (e : N*a ≤ n*q)
    (d : Wall.height w 0) (l : Mosaic.Layout n L N)
    (A : Rect K N k) (B : Rect K k N) :
    (Sweep.revise θ l 0 w A B).cost ≤ 6000*(C*(L*(n*n)+n*q*k)) := by
  have p : Sweep.Price θ K k a C := u b h
  have x := Sweep.sketch_ok p B
  have r := amend_cost v l (Sweep.inject x A) (b.trans_le h) d
    (Sweep.draft A B (Sweep.sketch θ B).value).front (Sweep.draft A B (Sweep.sketch θ B).value).back
  have t₀ := Nat.mul_le_mul_left (2000*C*(n*q)) x.size
  have t₁ := Nat.mul_le_mul_left (300*N) (Nat.add_le_add_right x.size 1)
  have y := Sweep.sketch_price p h B
  have t := Sweep.render_cost p x.size h A B
  have j := (Nat.le_mul_of_pos_right N b).trans
    ((Nat.le_mul_of_pos_right _ p.rate).trans (Nat.le_mul_of_pos_left _ v.charge))
  have j₀ := (Nat.le_mul_of_pos_right (N*k) p.rate).trans
    (Nat.le_mul_of_pos_left _ v.charge)
  have m := Nat.mul_le_mul_left C (Nat.mul_le_mul_right k e)
  have c := b.trans_le h
  simp only [Sweep.revise,Sweep.render_eq p x.size,callWith,fields,sendArgs,fetch1,pass1,
    produce,store1,returnArgs]
  ring_nf at r t₀ t₁ y t j j₀ m ⊢
  omega

end Diagonal

end Wide

end
end FastLDMI.Blocking.Tree.Tier
