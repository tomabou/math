import FastLDMI.Audit.Whole.Transfer
import FastLDMI.Global.Concrete.Settings

/-! # Fixed concrete settings determine the exact public journal -/

namespace FastLDMI.Global.Concrete
open Blocking.Tree.BandInput.Swift (Reader Available)
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 240000


/-- No determinism hypothesis needs to be supplied to the compiled
program by its caller. -/
theorem hardware_fixed (x : Hardware) (v : x.Valid) : (x.program v).Fixed := by
  obtain ⟨s,rfl⟩ := v
  rw [program_eq]
  unfold Program.Fixed
  rw [pages_eq]
  exact s.plan.q.fixed s.positive (Spiral.kit_valid s.bounds s.positive s.sufficient)

theorem compiled_fixed {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) : (compiled a).Fixed :=
  hardware_fixed _ a.property

/-- The same finite settings work over all fields and all dimensions.
The pairing of the output and the entire journal is unique. -/
theorem journals (ω : Reader) (sw : Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) {ε : ℝ} (h : 0 < ε) :
    ∃ a : Settings ω p v, ∃ C : ℝ, 0 < C ∧ (compiled a).JournalBound ε C := by
  obtain ⟨a,r⟩ := optimizes ω sw p v h
  exact ⟨a,r.with_journal (compiled_fixed a)⟩

end
end FastLDMI.Global.Concrete
