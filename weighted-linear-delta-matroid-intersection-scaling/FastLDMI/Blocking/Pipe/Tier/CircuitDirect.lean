import FastLDMI.Blocking.Pipe.Tier.CircuitDirectPrice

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


/-- The room dimensions are static parameters. Once they are well formed,
the entire builder is a recursive function of the inputs, including its
parser, and the operation count is one component of the return pair. -/
def directBuilder : Builder where
  run {d} {_ _ _ _} _ _ z y u b :=
    ∃ (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side),
      b = Lite.Wire.direct (preparedZone z y) (slotRoom h short) (blocks y) y.labels u

theorem direct_builds : Builds directBuilder := by
  constructor
  · intro d V W D K _ _ z y u b c p q
    obtain ⟨_,_,rfl⟩ := p
    obtain ⟨_,_,rfl⟩ := q
    rfl
  intro d V W D K _ _ z y u out h short a g v
  have p : (preparedZone z y).plan.base = z.color y.live := a.colors
  have b : Palette (preparedZone z y).matrix (preparedZone z y).sources
      (preparedZone z y).live (preparedZone z y).plan.base := by
    rw [p];exact a.hue
  have f : VerifiedPeriod (preparedZone z y).matrix (preparedZone z y).sources
      (preparedZone z y).live (preparedZone z y).plan.base out := by
    rw [p];exact g
  obtain ⟨r,t,k⟩ := compile_ok (w₀:=preparedZone z y) (slotRoom h short) a.guide b f v.strip
  have cap : u.layers.length = (blocks y).length := by
    obtain ⟨_,e,_⟩ := v.strip
    exact packed_length e
  obtain ⟨m,n⟩ := direct_allowance h short z y u cap v.volume
  obtain ⟨l,w⟩ := t.direct
  refine ⟨_,⟨h,short,rfl⟩,?_,?_,w.trans ((Nat.add_le_add_right k.cost _).trans n)⟩
  · rw [l]
    have e := k.encodes
    rw [p] at e
    exact e
  rw [l]
  exact k.size.trans m


end BandInput.Swift
end
end FastLDMI.Blocking.Tree

