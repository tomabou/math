import NR53.EchoCharge
import NR53.NextData
import NR53.EchoFlags
import NR53.EchoRising
import NR53.StackWalk

/-! Only the previous move contributes to the saved state. A reset disables prediction, and an opening disables it for precisely the following move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs Wedge Stages
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
variable {m : Mid F} {w : Motion} {l : Reply F} {q : Mem ℕ}

def admissible (x : Cabinet F) :=
  ∃ (n : ℕ) (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)), Stacked R x P

theorem accepted (z : Stacked R x P) : admissible x := ⟨n,U,H,inferInstance,D,R,P,z⟩

end NR53.Front.EchoCheck
