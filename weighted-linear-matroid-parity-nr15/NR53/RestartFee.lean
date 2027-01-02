import NR53.RestartCopy

/-! Express reindexing and contact formation in terms of the old dimensions and the exact number of archived nodes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}
variable {U : ι → ℝ}

def fee (σ : ℝ) (p r n d b : ℕ) :=
  let m := d+b+1
  (n:ℝ)+p+r+1+((logFactor (2*(n+m))+1:ℕ):ℝ)*WideChoice.tariff σ m (n+m)

end NR53.Branched.Restart
