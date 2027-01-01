import FastLDMI.Blocking.Pipe.Tier.LitePrepare

/-! Analyze a true-flag schedule, with an extra full pulse whenever the source stage emits a reply. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

abbrev Answer (d : Curve.Sizes) (D K : Type) :=
  Lite.Station.Artifact (Ticket D d.capacity) (Index d) (Label d) K

def charged (z : BandInput d V W D K) (y : Prepared d D K)
    (out : z.Log y.live) (b : Spool.Bill (Index d)) :=
  ∃ vs, Timed true (preparedZone z y).plan z.raw z.sources y.live
    (installation z y).value.names (preparedZone z y).ports (Fuel.store d.capacity)
    (blocks y) (preparedZone z y).stamp y.labels out vs b

structure Measured (z : BandInput d V W D K) (y : Prepared d D K)
    (out : z.Log y.live) (b : Spool.Bill (Index d)) (n : ℕ) : Prop where
  route : Bank.Period (numericOrder d.capacity) z.raw z.sources y.live (z.color y.live)
    d.side d.levels (Fuel.store d.capacity) z.asks out
  trial : charged z y out b
  full : b.full ≤ 100 * (2*z.roots y.live out+2*out.size+d.levels)
  test : Test (Lite.lead true z.raw z.sources (preparedZone z y).plan
    (installation z y).value.names (preparedZone z y).ports y.live (blocks y)
    (preparedZone z y).stamp) (taken out) out.winner.isSome (Lite.markTime b n)
  sources : n ≤ serialBudget (2*z.roots y.live out+2*out.size+d.levels)

theorem measured (h : Curve.Balanced d) (a : Ready z y) :
    ∃ out b n, Measured z y out b n := by
  have f := a.room.storage h
  have q := capacity h
  obtain ⟨out,v,_⟩ := Bank.period a.guide a.hue q f (numericOrder d.capacity)
  have u := Bank.program_valid (o:=numericOrder d.capacity) (cap:=Fuel.store d.capacity)
    a.guide a.hue q
  have m : 2*Fintype.card (Index d)+2*z.asks.length+
      (Bank.rows (y.live \ z.sources) d.side d.levels).length ≤ Fuel.store d.capacity := by
    rw [Bank.rows_length];exact f
  obtain ⟨vs,b,n,g,w,j,s⟩ := Lite.amplified u a.guide a.hue Bank.sockets
    (Bank.stamps (by omega)) m v
  refine ⟨out,b,n,v,⟨vs,?_⟩,?_,?_,?_⟩
  · rw [installed]
    unfold preparedZone blocks
    rw [a.colors,a.labels,a.ordinary];exact g
  · simpa only [Ending.volume,Bank.rows_length] using w
  · rw [installed]
    unfold preparedZone blocks
    rw [a.colors,a.ordinary];exact j
  simpa only [Ending.volume,Bank.rows_length] using s

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

