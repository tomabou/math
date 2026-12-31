import Rank2.Device.File.Complete
import Rank2.Uniform.Rate

/-! The external configuration is a precision index and a flat file of
natural numbers. Admissibility is a proposition and is erased. The
finite file contains no procedure or callback and no entry from the
input field. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace Rank2.Device
open Online File
open Synth (slack slack_pos)

/-- All data fixed at a given slack. There is no runtime dependence on
the mathematical witness for the admissibility of these constants. -/
structure Image where
  precision : ℕ
  words : List ℕ
  valid : ∃ s : Source, put s = words ∧ Valid s (slack precision)

namespace Image

def origin (r : Image) : Guard Source := Guard.wrap r.valid.choose

theorem describes (r : Image) :
    put r.origin.spec = r.words ∧ Valid r.origin.spec (slack r.precision) := by
  rw [origin,Guard.spec_wrap]
  exact r.valid.choose_spec

@[noinline,nospecialize] def load (r : Image) : Source :=
  (Codec.read r.words r.origin r.describes.1).val

theorem load_eq (r : Image) : r.load = r.origin.spec :=
  (Codec.read r.words r.origin r.describes.1).property

theorem roundtrip (r : Image) : put r.load = r.words := by
  rw [load_eq]
  exact r.describes.1

def program (r : Image) := build r.load

theorem verified (r : Image) : Valid r.load (slack r.precision) := by
  rw [load_eq]
  exact r.describes.2

theorem sound (r : Image) : ∃ A, Complete.Guarantees r.program (slack r.precision) A :=
  r.verified.works (slack_pos _)

theorem exists_for (i : ℕ) : ∃ r : Image, r.precision = i := by
  obtain ⟨s,h⟩ := source (slack_pos i)
  exact ⟨⟨i,put s,s,rfl,h⟩,rfl⟩

end Image
end Rank2.Device
