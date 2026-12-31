import NR53.OneSidePrice

/-! Pairing data of the original leaves can be recovered from all closed two-axis tests. It also fixes the input fee parity. -/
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

set_option linter.unusedSectionVars false
variable {X₀ X₁ : Finset (Ext F (I → F))} {z₁ z₂ : Ext F (I → F)}
  {n m : ℕ}

namespace Structure

def Pairs (R : I → I → Prop) : Structure I → Prop
  | .void => True
  | .pair j i => R j i
  | .merge α β => Pairs R α ∧ Pairs R β
  | .stretchBy _ α => Pairs R α

theorem pairs_of_closed (R : I → I → Prop) {U : Type} (Q : U → List I)
    (h : ∀ b, α.Closed (Q b))
    (d : ∀ i ∈ α.zone, ∀ k ∈ α.zone, i ≠ k →
      (∀ b, i ∈ Q b ↔ k ∈ Q b) → R i k)
    (g : Built r α π p s P₀ A₀) : Pairs R α := by
  induction g with
  | void => trivial
  | pair e _ _ => exact d _ (.inl rfl) _ (.inr rfl) e.symm h
  | merge _ _ _ x y =>
    exact ⟨x (fun i => (h i).1) (fun _ a _ b => d _ (.inl a) _ (.inl b)),
      y (fun i => (h i).2) (fun _ a _ b => d _ (.inr a) _ (.inr b))⟩
  | raise _ _ _ _ _ _ _ _ _ x => exact x h d
  | adjust _ _ _ x => exact x h d

theorem Pairs.even {R : I → I → Prop} (e : Pairs R α)
    (a : ∀ j i, R j i → (π i + π j)%2 = 0) :
    α.EvenFees π := by
  induction α with
  | void => trivial
  | pair j i => exact a _ _ e
  | merge _ _ f g => exact ⟨f e.1,g e.2⟩
  | stretchBy _ _ f => exact f e

end Structure
end Spin

end NR53.Wedge
