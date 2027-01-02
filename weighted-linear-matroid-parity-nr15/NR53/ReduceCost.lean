import NR53.ReduceStep
import NR53.Argmax
import NR53.Budget

/-! Charge the full mask and the full row in every iteration, including the iterations without merging. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type}

def line (n : ℕ) : ℝ := (n:ℝ)+1

theorem line_pos (n : ℕ) : 1 ≤ line n := le_add_of_nonneg_left (by positivity)
theorem line_size (n : ℕ) : (n:ℝ) ≤ line n := le_add_of_nonneg_right zero_le_one

/-! A single paid pass over the packet, with a bound linear in the number of raw slots and the width. -/

def expense (b n : ℕ) : ℝ := b * line n + 1

end NR53.Branched.Reduce
