import NR53.RegistryTop

/-! Complete public input of a single masked run with all labels enabled. Only the row and pair layouts and ordinary query parameters are supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary
open Skew Skew.Hubs Wedge Wedge.Recover
open Recovery.Extract Substitute.Pool

section

abbrev Call (F : Type) := (PricedData F × ℕ) × (ℕ × Mem ℕ) ×
  (ℕ × Answer × Mem ℕ) × ℕ × ℕ × Bool
namespace Call
variable (x : Call F) {I : Type*}

def size := x.1.1.1.1.1
def pairs := x.2.1.1
def m := x.1.1.1.1.2
def rows := x.2.2.1.1

end Call

end

/-! All labels, pointers and history tables are computed inside the program. The time for their construction is included before any ordinary request. -/
namespace Call
variable {I : Type*} (v : I → Call F)

end Call

end NR53.Packing
