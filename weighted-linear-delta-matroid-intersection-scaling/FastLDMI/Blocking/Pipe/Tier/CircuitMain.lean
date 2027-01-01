import FastLDMI.Blocking.Pipe.Tier.CircuitPrice

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
open Lite.Wire
noncomputable section
set_option synthInstance.maxSize 1800

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {u : Strip d K} {out : z.Log y.live} {r s n : ℕ}


/-- The two inequalities are static formation conditions on the
selected room. Neither the semantic log nor a winning plan is an input. -/
def circuitBuilder : Builder where
  run {d} {_ _ _ _} _ _ z y u b :=
    ∃ (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side),
      BuildsChart (preparedZone z y) (slotRoom h short) (blocks y) y.labels u b

theorem circuit_builds : Builds circuitBuilder := by
  constructor
  · intro d V W D K _ _ z y u b c p q
    obtain ⟨h,t,r⟩ := p
    obtain ⟨h',t',s⟩ := q
    exact r.unique s
  intro d V W D K _ _ z y u out h short a g v
  have p : (preparedZone z y).plan.base = z.color y.live := a.colors
  have b : Palette (preparedZone z y).matrix (preparedZone z y).sources
      (preparedZone z y).live (preparedZone z y).plan.base := by
    rw [p];exact a.hue
  have f : VerifiedPeriod (preparedZone z y).matrix (preparedZone z y).sources
      (preparedZone z y).live (preparedZone z y).plan.base out := by
    rw [p];exact g
  obtain ⟨r,t,k⟩ := compile_ok (w₀:=preparedZone z y) (slotRoom h short) a.guide b f v.strip
  obtain ⟨m,n⟩ := build_allowance h short z y v.volume
  refine ⟨r,⟨h,short,t⟩,?_,k.size.trans m,k.cost.trans n⟩
  have e := k.encodes
  rw [p] at e
  exact e

theorem exists_builder : ∃ r, Builds r := ⟨circuitBuilder,circuit_builds⟩


end BandInput.Swift
end
end FastLDMI.Blocking.Tree

