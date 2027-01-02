import NR53.SpinSeparate
import NR53.SpinResidual
import NR53.SpinGrade

/-! The leading part is unambiguous. A residual factor is uniquely specified by its constant coefficient and its creation equations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}

variable [Fintype I]

theorem identical (a : Exposure p s w b x y) {z : D} (r : Exposure p s w b x z) :
    y = z := by
  refine sub_eq_zero.mp (separate (fun t => ∃ u d, Exposure p s u d (0:D) t)
    ?_ ?_ (y-z) ⟨w,b,by simpa only [sub_self] using a.sub r⟩)
  · rintro t ⟨u,d,m⟩
    rw [m.scalar.2,map_zero,ite_self]
  · rintro i t ⟨u,d,m⟩
    exact ⟨_,_,by simpa only [map_zero] using lower m i⟩

end Spin

end NR53.Wedge
