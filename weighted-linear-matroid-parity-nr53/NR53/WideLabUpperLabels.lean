import NR53.WideLabUpperSupport
import NR53.RefillForest

/-! A terminal name identifies its precise ordinary pair or cut support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader

open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}

def localName (root : Fin n → Fin n) (j i : Fin n) :=
  root j = j ∧ root i = j ∧ ∀ k, root k = j → k = j ∨ k = i

def Labels (root ρ : Fin n → Fin n) : Upper (Fin n) → Prop
  | .real α => α.Pairs (localName root)
  | .cut _ α => ∀ j ∈ α.zone, root j = ρ j ∧ ∀ k, k ∈ α.zone ↔ root k = root j
  | .merge a b => Labels root ρ a ∧ Labels root ρ b
  | .rise _ a => Labels root ρ a

theorem Labels.congr {ρ' : Fin n → Fin n} (g : Labels root ρ c)
    (e : ∀ i ∈ c.zone, ρ i = ρ' i) : Labels root ρ' c := by
  induction c with
  | real => exact g
  | cut _ α =>
    intro j h
    exact ⟨((g j h).1.trans (e j h)),(g j h).2⟩
  | merge a b x y =>
    exact ⟨x g.1 (fun i h => e i (.inl h)),y g.2 (fun i h => e i (.inr h))⟩
  | rise _ _ h => exact h g e

end NR53.Branched.Refill
