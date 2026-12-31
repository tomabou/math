import NR53.TieLabSaveEnds

/-! One certificate for the actual decision made by the step program. -/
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

open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (e : Guard.Kit F δ) (z : Solver F δ)
variable {D : Board F} (y : Trip F)

theorem Trip.receipt (v : Opened y.x y.c y.sight) :
    ∃ b, Receipt e z y.x y.c y.u y.N y.b (y.tick e z) b (y.lump e z) := by
  unfold Trip.tick Trip.lump
  split
  next w => exact ⟨_,y.special_receipt e z w⟩
  next w =>
    split
    next a => exact y.save e z (Bool.eq_false_iff.mpr w) a v
    next a => exact z.receipt e (y.call w a) v

end NR53.Branched.Rescan.Outer
