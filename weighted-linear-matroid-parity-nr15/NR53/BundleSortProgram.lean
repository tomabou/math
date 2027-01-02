import NR53.BundleSortFill
import NR53.StableRankDebit
import NR53.SparseVisitPurse
import NR53.BundleSortTape

/-! Validate the chronological tree created by the computed tape, with spare room for this event. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {H n i j l k m : ℕ} {α : I → X}
  {S U : Finset ℕ} {A B : Finset (Fin n)} {x y : Fin n}
  {ρ : Fin n → ℕ} {σ : Fin n → Bool} {t : Book} {ds : List Edit}
  {r : Mem ℕ} {p : Mem Bool}

/-! Construction of an order tree and its free space by a deterministic program given only side counts, flags and ranks. -/
def entryBill (n : ℕ) := (n+1)*(logFactor n)^2

end NR53.OrderTree.Log
