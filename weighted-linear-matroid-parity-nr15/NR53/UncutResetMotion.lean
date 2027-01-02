import NR53.TraceWalk

/-! The unmasked inverse shears transport the entire starting form through a postorder recording. No internal coefficients are discarded. -/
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
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {a₀ a₁ m n : ℕ}
set_option linter.unusedSectionVars false

theorem mat_identity (a : I → F) : mat (LinearEquiv.refl F (Ext F (I → F))) a = a := by
  change (vac (1 : Ext F (I → F)))⁻¹ • firstVec (gen F a) = a
  simp

theorem Kept.transport (e : Kept κ.Known r o α π p s P₀ A₀) (f : κ.Follows g)
    (a b : I → F) :
    (g (o+α.nodes)).val (mat A₀ a) (mat A₀ b) = (g o).val a b := by
  induction e generalizing a b with
  | void => rw [mat_identity,mat_identity];rfl
  | pair => rw [mat_identity,mat_identity];rfl
  | @merge o α β _ _ _ _ _ A₀ A₁ u _ _ x y =>
    rw [Structure.nodes,← Nat.add_assoc,unit_mat u.taped.built.operator u.taped.built.confined.one,
      LinearMap.comp_apply,LinearMap.comp_apply,y,x]
  | @raise o α π p s P₀ A₀ l j v h A e _ _ _ _ _ _ _ _ _ w x =>
    rw [Structure.nodes,← Nat.add_assoc,f.move w h,
      unit_mat e.taped.built.operator e.taped.built.confined.one,
      LinearMap.comp_apply,LinearMap.comp_apply,lift_mat]
    change (g (o+α.nodes)).val ((shear j v h).symm (shear j v h (mat A₀ a)))
      ((shear j v h).symm (shear j v h (mat A₀ b))) = _
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,x]
  | adjust _ _ _ x => exact x a b

theorem Kept.all_entries (e : Kept κ.Known r 0 α π p s P₀ A₀) (c : κ.count = α.nodes)
    (K : Form F (I → F)) (a b : I → F) :
    (κ.motion K κ.count).val (mat A₀ a) (mat A₀ b) = K.val a b := by
  have y := e.transport (κ.follows_motion K) a b
  rw [zero_add,← c] at y
  exact y

end Spin

end NR53.Wedge
