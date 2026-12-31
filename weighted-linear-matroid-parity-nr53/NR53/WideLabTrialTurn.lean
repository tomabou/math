import NR53.WideLabTrialStrict

/-! At a cut itself the unmodified upper part of the branch is the identity. Two forced positions suffice for its odd test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}

variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}

variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}

variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

variable {κ₀ : Archive F (Fin n)} {whereAt : ℕ → ℕ} {idx₀ : ℕ}
    {π₃ s₃ : Fin n → ℤ} {C : Matrix (Fin n) (Fin n) F}

def Tick (_z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (slots : Slots V ε₀) (l₁ : List V) (H : Form F (Fin m → F))
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m))
    (bottom : V → ℕ) (time : V → ℤ) (g : V) :=
  let a := j₁ g
  let b := (δ₀ g).pin
  Question e slots B U D l₁ H r₃ r₄ Δ (bottom g + (Γ g).nodes) (Γ g).zone
    (edge a b (B.price g ∘ e) b) (edge a b (B.side ∘ e) b)
    (time g) (tipForm (LinearEquiv.refl _ _) b)

theorem Shelved.turn
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (a : Tick z slots₀ l₁ H r₃ r₄ Δ bottom time g)
    (vacant : ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      physical (form (LinearEquiv.refl _ _)) i j = physical H i j) :
    Redo r₃ r₄ Δ (bottom g + (Γ g).nodes) (Γ g).zone
      (edge (j₁ g) (δ₀ g).pin (B.price g ∘ e) (δ₀ g).pin)
      (edge (j₁ g) (δ₀ g).pin (B.side ∘ e) (δ₀ g).pin)
      (time g) (δ₀ g).pin ((U₀ g).trans ((δ₀ g).op (j₁ g))) := by
  have l : ClosedCuts e B (Γ g).zone [g].toFinset := by
    rw [z.zone]
    constructor
    · intro k b i m
      simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,mem_singleton] at b
      subst k
      exact m
    intro i m k b
    rw [B.eq b m]
    simp
  exact Question.use a z ok (by simp) l t (fun z => ⟨z,fun _ => rfl⟩) rfl vacant

end Ledger
end NR53.Wedge.Spin.Deferred
