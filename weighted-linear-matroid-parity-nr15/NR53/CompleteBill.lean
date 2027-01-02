import NR53.TierUnits

/-! A complete unit-augmentation run pays only its realized gain and a search term with row exponent three halves. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] [DecidableEq F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*}

open NR53.Interval

def finishUnits (m g : ℕ) := max (m^18) (g*m^12)

end NR53.Ordinary.Route
