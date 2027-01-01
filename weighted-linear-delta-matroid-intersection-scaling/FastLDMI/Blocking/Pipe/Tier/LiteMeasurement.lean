import FastLDMI.Blocking.Pipe.Tier.LiteSchedule

/-! The exported gas bound and period certificate. -/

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

theorem aligned (a : Ready z y) :
    (preparedZone z y).plan.base = z.color y.live := a.colors

theorem Measured.meter (v : Measured z y out b n) (h : Curve.Balanced d)
    (a : Ready z y) :
    totalGas d.levels d.trail (7*d.levels+3) (Lite.markTime b n) ≤
      50000*Fuel.units d (z.roots y.live out) out.size := by
  obtain ⟨vs,t⟩ := v.trial
  obtain ⟨l,u,_⟩ := t.size
  rw [tiled] at l
  rw [tiled,aligned a] at u
  have j : (vs.map freight).sum ≤ 24000*Fuel.units d (z.roots y.live out) out.size :=
    Fuel.per_load h l u
  refine gas h ?_ v.full ?_ v.sources
  · have k := v.route.log.2.1
    have q := t.ticks
    omega
  have c := t.columns
  rw [aligned a] at c
  exact card_le_card c

theorem Measured.solved (v : Measured z y out b n) (a : Ready z y) :
    VerifiedPeriod z.raw z.sources y.live (z.color y.live) out := by
  obtain ⟨_,t⟩ := v.trial
  have w := t.correct
  rw [aligned a] at w
  exact w

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

