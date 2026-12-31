import NR53.CostTrials

/-! Uniform compiled copy and readout routines. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Front
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

abbrev Probe (F : Type) := PricedData F × Mem ℕ × ℕ

def packet (x : Probe F) := copies x.1 x.2.1 x.2.2

def reports (x : Probe F) := minimumFees (packet x)

end NR53.Ordinary
