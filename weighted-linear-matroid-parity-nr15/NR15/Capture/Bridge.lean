import NR15.Capture.Toggle
import NR15.Capture.Rename
import NR15.Capture.Canonical
import NR15.Chart.Spin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable [DecidableEq F] {g : Tableau F}
theorem saved_iff (e : readable n g = physical B) :
    Saved A J a (scalarRow B) D ↔ Chart.Recorded A J a g D := by
  unfold Saved Chart.Recorded
  simp only [canonical,e]

theorem Saved.same (h : Saved A J a u D) (g : ∀ x, u x = v x) : Saved A J a v D :=
  h.parallel (fun x => by rw [g])

end NR15.Capture
