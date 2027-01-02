import NR53.SwapNext
import NR53.OpenMix
import NR53.Commute

/-! Isolate one child in a product of exposed responses, including the option of its empty response. -/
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

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {H : Type} {S : Set H} {m : H → Set I} {e : H → I}
  {b₁ b₂ : H → Set (Ext F (I → F))} {r : H}

omit [Fintype I] in
theorem star_central (h : x ∈ stars F a L) (z : D) : z*x = x*z := by
  rcases h with rfl | ⟨i,_,_,rfl⟩
  · simp
  let s := fun _ : I => (1 : ℤ)
  have u := (Exposure.atom (F:=F) s s i).product (Exposure.atom s s a)
  exact u.central (fun _ => rfl) (by decide) z

omit [Fintype I] in
theorem star_on (h : x ∈ stars F a L) (e : a ∈ L) : OnAxes L x := by
  rcases h with rfl|⟨i,m,_,rfl⟩
  · exact .unit
  · simpa using ((OnAxes.unit (F:=F) (S:=L)).left e).left m

end Spin

end NR53.Wedge
