import NR53.CompleteBill
import NR53.TierCall

/-! Implement the complete run from the given root. Its stopping distance is the actual height read from the initialized state. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}

open Ordinary.Route

def completedUnits (v : ℕ) (y : Loom F) :=
  finishUnits v (y.profit (y.middle y.r))

def second (x : Request F) :=
  if x.2.1^8 < x.1.s then whole x.2.1 else completedUnits x.2.1 x.1

theorem second_cap (p : 0 < x.1.r) (v : 0 < x.2.1) :
    second x ≤ whole x.2.1 := by
  rw [second]
  split
  · exact le_rfl
  next g =>
    have q := (middle_spec p x.1.r).volume
    apply max_le
    · exact Nat.pow_le_pow_right v (by decide)
    · exact (Nat.mul_le_mul_right (x.2.1^12)
        (show x.1.profit (x.1.middle x.1.r) ≤ x.2.1^8 by omega)).trans_eq (by unfold whole; ring)
end NR53.Interval
