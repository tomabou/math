import FastLDMI.Audit.CallTree.Native
import FastLDMI.Global.Concrete.Settings

/-! # Coverage and determinism at the cleared hardware boundary -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 270000

variable {K : Type} [Field K] [DecidableEq K] {D n x y m i : ℕ} {ε : ℝ}


namespace Concrete
open Blocking.Tree.BandInput.Swift (Reader Available)

theorem hardware_native (x : Hardware) (v : x.Valid) : (x.program v).Native := by
  obtain ⟨s,rfl⟩ := v
  rw [program_eq]
  unfold Program.Native
  rw [pages_eq]
  exact s.plan.q.native s.positive (Spiral.kit_valid s.bounds s.positive s.sufficient)

theorem compiled_native {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) : (compiled a).Native :=
  hardware_native _ a.property

theorem compiled_rigid {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) : (compiled a).Rigid :=
  (compiled_native a).rigid

/-- Uniqueness of the full expansion also holds on arbitrary proper
fragments of a run, without a skew-input hypothesis. -/
theorem unique_calls {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) (l : Whole.Tape (calls ((compiled a).pages K n x y))) :
    ∃! f : CallTree.Forest ((compiled a).pages K n x y),
      CallTree.forget f = l ∧ CallTree.total f = Whole.ticks l :=
  (compiled_rigid a K n x y).expand_unique l

end Concrete

end
end FastLDMI.Global
