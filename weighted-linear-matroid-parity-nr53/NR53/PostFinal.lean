import NR53.PostReturn
import NR53.PostSteps

/-! Write back all selected pivots, prices, masks and local coefficient rows using only charged scalar operations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
section
open Finset Matrix Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Job F} {z : ι → Job F} {s : ℝ}

abbrev Result (F : Type) := Replace.Packet F × Mem ℤ × Replace.Report F

namespace Job

end Job

end

/-! All fields of the new archive and its exposed prices follow from the computed data. The target matrix may be in any compatible pivot order. -/
section
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}
variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

namespace Prepared
variable (a : Prepared x e r α π p s P₀ A₀ A Z W)
include a

end Prepared

end

end NR53.Postorder
