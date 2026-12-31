import NR53.TieLabLaneControl

/-! A single step of the digit solver handles every positive survivor count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (y : Trip F) (v : I → Trip F) (e : Guard.Kit F δ) (z : Solver F δ)

def Trip.tick :=
  if r : y.branch = true then y.fastBoard e else
  if a : y.side then y.result e a else z.out (y.call r a)

def Trip.lump :=
  if r : y.branch = true then y.peak e else
  if a : y.side then y.ordinaryTime e a else y.cap δ + z.bill (y.call r a)

def Trip.delay := logFactor (z.H*y.N)

theorem Trip.min_time : y.cap δ ≤ y.lump e z := by
  unfold Trip.lump
  split
  · exact y.peak_initial e
  split
  · exact (y.due_left δ).trans (y.ordinary_left e _)
  exact le_add_of_nonneg_right (z.positive _)

theorem Trip.enough_time : 1 ≤ y.lump e z := Guard.one.trans (y.min_time e z)

theorem Trip.min_delay : y.pause ≤ y.delay z :=
  logFactor_mono (Nat.le_mul_of_pos_left _ z.space)

theorem Trip.good_tick : Good y.x y.c y.u y.N (y.tick e z) := by
  unfold Trip.tick
  split
  next r => exact (y.independent e r).1
  split
  next h => exact (y.correct e h (Bool.eq_false_iff.mpr ‹_›)).endAt
  next r a => exact (z.correct (y.call r a)).good

end NR53.Branched.Rescan.Outer
