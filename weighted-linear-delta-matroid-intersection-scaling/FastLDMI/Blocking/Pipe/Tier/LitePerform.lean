import FastLDMI.Blocking.Pipe.Tier.LiteMeasurement

/-! The public fields determine the entire search and replay regardless of the auxiliary certificate used to justify them. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {n : ℕ} {b : Spool.Bill (Index d)} {out : z.Log y.live}

def Perform (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K) :=
  ∃ h short, ∃ a : Ready z y, Lite.Station.Produce (installation z y).value.names
    (pilot h short a) (Fuel.store d.capacity) d.trail y.labels u

theorem Perform.unique {u v : Answer d D K} (p : Perform z y u) (q : Perform z y v) :
    u = v := by
  obtain ⟨_,_,_,a⟩ := p
  obtain ⟨_,_,_,b⟩ := q
  exact a.unique b

theorem Measured.perform (v : Measured z y out b n) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    ∃ u, Perform z y u ∧ Lite.Station.Retention (preparedZone z y)
      (slotRoom h short) (blocks y) y.labels d.trail out (Lite.markTime b n) u := by
  obtain ⟨vs,t⟩ := v.trial
  have k := capacity h
  have e := a.room.storage h
  have m := offered a
  have q : Scan (preparedZone z y).plan.row z.sources y.live (preparedZone z y).stamp
      _ (Memo.Link.first _) (preparedZone z y).plan.base y.labels out := by
    rw [aligned a,a.labels]
    exact v.route
  have r := positive_trail h
  have u := Bank.program_valid (o:=numericOrder d.capacity) (cap:=Fuel.store d.capacity)
    a.guide a.hue k
  have l := Bank.sockets (o:=numericOrder d.capacity) (base:=z.color y.live)
    (cap:=Fuel.store d.capacity)
  have j : 2*Fintype.card (Index d)+2*y.labels.length+(blocks y).length ≤ Fuel.store d.capacity := by
    rw [a.labels,tiled];exact e
  obtain ⟨p,g,s⟩ := Lite.Station.produce_spec (μ:=(installation z y).value.names)
    (n:=n) (cap:=Fuel.store d.capacity) (pilot h short a) t q (by
      rw [installed];unfold preparedZone blocks;rw [a.ordinary,a.colors];exact u)
    j v.test (by rw [tiled,aligned a];exact v.sources)
    (by rw [aligned a];exact a.hue)
    (by rw [installed];unfold preparedZone;rw [a.colors];exact l)
    (by rw [installed];exact Bank.stamps (by omega)) r
  exact ⟨_,⟨_,_,_,g⟩,s⟩

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

