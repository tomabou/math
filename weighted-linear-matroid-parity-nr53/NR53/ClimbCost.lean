import NR53.PostMove

/-! Find the maximum increase and raise temporary tip prices before
the support extraction. Decode the result with the old roster. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

abbrev Ramp (F : Type) := State F × Mem ℤ × Mem ℤ × Key F

def orderAt (x : Ramp F) := climb x.1.1.rows x.2.1 x.2.2.1 x.1.2.2 x.2.2.2

end NR53.Ordinary
