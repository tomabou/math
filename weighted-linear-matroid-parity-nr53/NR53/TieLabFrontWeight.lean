import NR53.TieLabFrontSheet
import NR53.TieLabLaneTask

/-! Preserve every ordinary marked weight even when the private columns carry marks. -/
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

variable {r p h n : ℕ} {A : Mat F r p} {D : Mat F (r+h+h) (p+h)}
    {J : Selection (p+h)} {W : Fin (p+h) → ℤ} {w : Fin p → ℤ}

theorem front_marked (a : Fin p → ℤ) (v : Mem Bool) (i : Fin p) :
    markedCost (Extra.pay h a) (chosen (p+h) v) (i.castAdd h) =
      markedCost a (chosen p v) i := by
  simp [markedCost,workCost,mark,chosen_iff]

theorem front_chosen (p h : ℕ) (v : Mem Bool) :
    Extra.front p h (chosen (p+h) v) = chosen p v := by
  ext i
  rw [Extra.front_iff]
  exact chosen_iff.trans (chosen_iff (u:=v) (i:=i)).symm

theorem forced (a : Extension A D) (b : CompletePairs D J) :
    J = Extra.encode (Extra.front p h J) univ := by
  conv => lhs;rw [← Extra.recover J]
  rw [(a.decode b).2]

end NR53.Branched.Rescan.Outer
