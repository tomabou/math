import Rank2.Uniform.Cost
import Rank2.Uniform.Supply
import Rank2.Abstract.Link

/-! A single executable generator for all shapes. No analytic constants,
field, input coefficients, or advice are arguments to the generator.
Its own running time is separate from the work of the generated code. -/
set_option autoImplicit false
namespace Rank2
open Synth Pencil Polynomial

theorem Synth.covered (s : ℕ) : Covered s :=
  covered_of s (fun ht => ht.certified le_rfl)

end Rank2
