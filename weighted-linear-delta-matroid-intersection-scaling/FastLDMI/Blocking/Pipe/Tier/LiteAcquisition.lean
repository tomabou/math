import FastLDMI.Blocking.Pipe.Tier.LitePerform

/-! An ordered, admissible answer prefix and a strip ready for deterministic circuit construction. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

def frontTime (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K) :=
  256*(u.cost+(installation z y).cost+60)

structure Acquired (z : BandInput d V W D K) (y : Prepared d D K)
    (u : Answer d D K) (out : z.Log y.live) : Prop where
  solved : VerifiedPeriod z.raw z.sources y.live (z.color y.live) out
  ordered : out.ordered = z.asks ∧ out.size + out.unused.length = z.asks.length ∧
    (out.winner = none → out.unused = [])
  strip : Retained z y u.value.2 out
  calls : u.value.1.record.length ≤ searches z.asks.length
  fresh : FreshFinal u.value.1
  ledger : ∀ l ∈ u.value.1.record, Regulated d.levels d.trail (7*d.levels+3)
    (50000*Fuel.units d (z.roots y.live out) out.size) l
  time : frontTime z y u ≤ 10^20*searches d.capacity * labor d (z.roots y.live out) out.size

theorem acquire (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    ∃ u out, Perform z y u ∧ Acquired z y u out := by
  obtain ⟨out,b,n,q⟩ := measured h a
  obtain ⟨u,t,p⟩ := q.perform h short a
  have s := q.meter h a
  have l := tiled y
  have w := work s
  have f := p.short
  refine ⟨_,_,t,q.solved a,q.route.prefix,⟨p.success,?_⟩,?_,p.fresh,?_,?_⟩
  · unfold Lite.Flow.units at w
    omega
  · rw [←a.labels];exact p.calls
  · intro j k
    have g := p.ledger j k
    rw [l] at g
    exact more g s
  have m := p.time
  rw [l] at m
  exact orientation h (m.trans (cpu h short s z y (offered a))) (installed_time z y)

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

