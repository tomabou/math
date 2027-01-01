import FastLDMI.Blocking.Pipe.Wide.Fees

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

namespace Feed
variable (g : Feed u bal live k)

include g in
theorem overhead (x : Tools) :
    (enter x bal u).cost ≤ (fresh x bal u).cost +
      (chosen x bal u).cost + 620*d.capacity := by
  have f := Wall.expose_time (standard bal) (fresh x bal u).value
  have b := writeSet_time u.ids
  have w := palette_time u.prior ((chosen x bal u).value.live \ u.sources) u.palette
  have s := Ticket.offer_time (fresh x bal u).value.base u.claims
  have y := g.small
  have v := g.length
  have p := positive_capacity bal
  simp only [chosen,data] at w
  simp only [enter,chosen,data,subtract_eq]
  scalar_charges

variable (a : Covers x d k c t)
include g a

theorem fresh_time :
    (fresh x bal u).cost*d.bulk ≤ 226000*tariff d c*(u.ids.length+d.trail) := by
  have h : Wall.height u.cache d.capacity := fun i =>
    (g.localDepth i).trans (bal.rank.trans bal.high)
  refine (Wall.fresh_time a.column (positive_capacity bal)
    bal.positive (standard bal) u.table u.lens u.ids u.cache g.rank h).trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Fuel.search_pos _)))
    (Nat.add_le_add_left (Fuel.bulk_le bal) _)

theorem cost :
    (enter x bal u).cost*d.bulk ≤ (chosen x bal u).cost*d.bulk +
      227000*tariff d c*(u.ids.length+d.trail) := by
  have y := Nat.mul_le_mul_right d.bulk (g.overhead x)
  have z := g.fresh_time a
  have f := levy a
  have p := Nat.le_mul_of_pos_right (tariff d c) (positive_trail bal)
  ring_nf at y z f p ⊢
  omega

end Feed


end
end FastLDMI.Blocking.Tree.Tier.Wide
