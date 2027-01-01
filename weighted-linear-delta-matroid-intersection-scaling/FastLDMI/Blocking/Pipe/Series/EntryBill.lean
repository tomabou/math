import FastLDMI.Blocking.Pipe.Series.Accessible

/-! Opening overhead excludes the activation charge, which has a separate decreasing cursor potential. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace BandInput
variable {z₀ : BandInput d V W D K} {live : SetOf d} {bal : Curve.Balanced d}

theorem Room.fresh_bill (a : Numeric.Rates x C d) (g : z₀.Room) :
    (z₀.fresh x a.shape).cost*d.bulk ≤
      226000*Fuel.tariff d x C*(z₀.ids.length+d.trail) := by
  have t : Wall.height z₀.cache d.capacity := fun i =>
    (g.localDepth i).trans (a.shape.rank.trans (Fuel.global_le a.shape))
  exact Fuel.post a (Wall.fresh_time a.columns.ticket (positive_capacity a.shape)
    a.shape.positive (Mosaic.standard a.shape) z₀.table z₀.lens z₀.ids z₀.cache g.global t)

theorem Room.overhead (a : Numeric.Rates x C d) (g : z₀.Room) :
    (z₀.enter x a.shape).cost ≤ (z₀.fresh x a.shape).cost +
      (z₀.activate x a.shape).cost + 620*d.capacity := by
  have f := Wall.expose_time (Mosaic.standard a.shape) (z₀.fresh x a.shape).value
  have t := writeSet_time z₀.ids
  have w := palette_time z₀.prior ((z₀.activate x a.shape).value.live \ z₀.sources) z₀.palette
  have s := Ticket.offer_time (z₀.fresh x a.shape).value.base z₀.claims
  have y := g.small
  have v := g.length
  have u := positive_capacity a.shape
  simp only [activate,data] at w
  simp only [enter,activate,data,subtract_eq]
  scalar_charges

theorem Room.entry_bill (a : Numeric.Rates x C d) (g : z₀.Room) :
    (z₀.enter x a.shape).cost*d.bulk ≤ (z₀.activate x a.shape).cost*d.bulk +
      227000*Fuel.tariff d x C*(z₀.ids.length+d.trail) := by
  have y := Nat.mul_le_mul_right d.bulk (g.overhead a)
  have z := g.fresh_bill a
  have f := Fuel.levy a
  have p := Nat.le_mul_of_pos_right (Fuel.tariff d x C) (positive_trail a.shape)
  ring_nf at y z f p ⊢
  omega

end BandInput

end
end FastLDMI.Blocking.Tree
