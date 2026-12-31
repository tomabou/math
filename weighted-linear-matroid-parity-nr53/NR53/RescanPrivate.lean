import NR53.RescanNext
import NR53.Private

/-! Private pair differences inject into the disappearing singleton indices. No private membership tests are needed in the observation scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}

section
open scoped symmDiff
open Extra
variable {E V : Selection p} {D : Mat F (r+h+h) (p+h)}

def Controlled (A : Mat F r p) (V : Selection p) :=
  ∀ (J : Selection p) (S : Selection r) (K : Selection p) (T : Selection r),
    Completed A J S → Completed A K T → T ⊆ S → mismatch J K V ≤ S.card - T.card

end

end NR53.Branched.Rescan
