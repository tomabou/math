import NR53.ReplaceNode

/-! Primal product and the per-step pivot checks for old-column exchanges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace
open Finset Matrix Skew Wedge Wedge.Spin Elim
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n j k m d : ℕ} {κ : Packet F}
   {B E : (Fin n → F) ≃ₗ[F] (Fin n → F)} {ι : Type*} {T : ι → ℝ}

def primal (κ : Packet F) (k : ℕ) := seq true (oldRule κ.2.1) (rows κ) k

structure Represents (n : ℕ) (κ : Packet F) (B : (Fin n → F) ≃ₗ[F] (Fin n → F)) : Prop where
  width : κ.2.1.1 = n
  pivot : ∀ k < κ.1, ∃ i : Fin n, (κ.2.1.2 k).1 = i.val ∧ rows κ k i.val = 1
  action : Replace.Realizes (Equiv.refl _) (primal κ κ.1) B

end NR53.Replace
