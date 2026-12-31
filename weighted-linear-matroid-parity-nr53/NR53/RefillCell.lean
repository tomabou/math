import NR53.RefillData

/-! The per-axis step reads a scalar, translates the price, and pushes a constant number of fields. No whole row or table is copied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {X : Type} {ι : Type*} {T : ι → ℝ} {v : ι → File F} {x : File F}

/-! All heads, exposed prices, and piles are formed in time proportional to the number of axis–record incidences inspected. -/

theorem fixed_width : Fixed F (fun x : File F => x.width) :=
  (Fixed.var (X:=File F)).fst.fst.snd.fst.fst.fst

end NR53.Branched.Refill
