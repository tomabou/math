import FastLDMI.Blocking.Pipe.Series.EntryBill

/-! A comparison round uses a delayed backend on the live transit positions. Only physically gathered tickets are offered. -/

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

abbrev SearchResult (d : Curve.Sizes) (D K : Type) :=
  Result (Decision (Index d) (Ticket D d.capacity) ×
    Resolution (Ticket D d.capacity) (Index d) K)

abbrev Log (z : BandInput d V W D K) (live : SetOf d) :=
  Bank.Schedule (D₀:=Ticket D d.capacity) (numericOrder d.capacity) z.raw z.sources
    live (z.color live) d.side d.levels (Fuel.store d.capacity)

def Routed (z : BandInput d V W D K) (y : Prepared d D K) (bal : Curve.Balanced d)
    (u : SearchResult d D K) :=
  ∃ a : Scalar.accurate z.raw y.ordinary d.side d.localRank y.data,
    Setup.Routed (numericOrder d.capacity) (numericOrder_dense d.capacity) z.raw z.sources
      y.live y.color d.side d.levels (Fuel.store d.capacity) d.levels d.trail false
      (.delayed (hotTile (Mosaic.side_pos bal) a)) y.labels u

structure Trace (z : BandInput d V W D K) (live : SetOf d) (u : SearchResult d D K)
    (out : z.Log live) (b : Spool.Bill (Index d)) : Prop where
  route : Bank.Period (numericOrder d.capacity) z.raw z.sources live (z.color live)
    d.side d.levels (Fuel.store d.capacity) z.asks out
  timed : ∃ vs, Fuel.Charged z.raw z.sources live (z.color live) d (Fuel.store d.capacity)
    z.asks out vs b
  bound : Setup.RoutedBill d.capacity (Fuel.store d.capacity) z.asks.length d.levels d.levels
    d.trail (Fuel.localWork d) b out u

theorem Routed.unique {j : Prepared d D K} {p q : SearchResult d D K}
    (u : z₀.Routed j bal p) (v : z₀.Routed j bal q) : p=q := by
  obtain ⟨_,a⟩ := u
  obtain ⟨_,b⟩ := v
  exact a.unique b

theorem Room.storage (h : Curve.Balanced d) (g : z₀.Room) :
    2*Fintype.card (Index d) + 2*z₀.asks.length+d.levels ≤ Fuel.store d.capacity := by
  have t := (Fuel.depth_le h).trans (Fuel.trail_le h)
  have e := g.small
  simp only [Index,Fintype.card_fin,asks,List.length_map,Fuel.store]
  omega

theorem capacity (h : Curve.Balanced d) : Fintype.card (Index d) ≤ d.side*d.levels := by
  rw [h.slabs];simp [Index]

end BandInput

end
end FastLDMI.Blocking.Tree
