import NR53.Repricing
import NR53.StackRead
import NR53.ClockCost
import NR53.RootMinor
import NR53.Flat
import NR53.TakeUnits
import NR53.CostTrials
import NR53.Stamp
import NR53.OrdinaryRun

/-! A full basis has no singleton. Every mask of ordinary names
specifies exactly one candidate, by toggling its indicated pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reprice
open Finset Matrix Skew Skew.Hubs Wedge Front Ordinary
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {a : Roster} {w : Fin p → ℤ}

abbrev Label (r p : ℕ) := Name p (∅ : Selection r)
abbrev FullOrder (J : Selection p) (r : ℕ) (a : Roster) :=
  Order J (∅ : Selection r) a

def index (r p : ℕ) : Label r p ≃ Fin p where
  toFun := Sum.elim id (fun i => False.elim (notMem_empty _ i.property))
  invFun := Sum.inl
  left_inv := by rintro (i | i);rfl;exact (notMem_empty _ i.property).elim
  right_inv _ := rfl

variable {Q : Finset (Label r p)}

end NR53.Reprice
