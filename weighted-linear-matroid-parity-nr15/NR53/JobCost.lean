import NR53.BasisJobs

/-! Construct the complete array of requests from the three
enumerations and their inverse lookup tables. -/
set_option autoImplicit false
namespace NR53.Reprice
open Finset Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : I → Input F} {v : I → Mem Bool} {j : I → ℕ}
abbrev Feed (F : Type) := (Input F × ℕ) × Mem Bool

theorem current_cost : Fixed F (fun z : Feed F => current z.1.1 z.2) :=
  Fixed.var.fst.fst.pair (Fixed.var.snd.pair (Fixed.bit false).empty)

end NR53.Reprice
