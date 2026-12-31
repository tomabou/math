import NR53.WideLabCircuitStages

/-! The entire pivot can be carried out at the original width. Discard retired axes after the one simultaneous pivot. -/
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

def contactForm (slots : Slots V ε₀) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (D : V → Act F n)
    (l : List V) (A : Form F (Fin n → F)) :=
  (stages slots B U D l).add (Pad ε₀ A)

theorem Shelved.compiled (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀) (slots : Slots V ε₀)
    (a : l₀.Nodup) (v : ∀ g, B.legal g (D g)) (A : Form F (Fin m → F)) :
    Route (e.trans ε₀) A (chain z.base U₀ δ₀ l₀)
      (contactForm slots B U D l₀ (Pad e A)) (slots.positions l₀)
      ((Crop.take F e).comp ((Crop.take F ε₀).comp (stages slots B U D l₀).transfer)) := by
  have h := schedule slots a B (fun g => (z.original.confined g).one)
    z.original.spin D (Pad e A)
  dsimp only at h
  rw [(isolate slots z.original.confined v).stages a] at h
  exact h.crop (z.tracked l₀)

theorem Shelved.pivoted (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀) (slots : Slots V ε₀)
    (a : l₀.Nodup) (u : ∀ g, B.legal g (D g)) (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    {q : Fin m → ℤ} {K : Form F (Fin m → F)}
    (v : Restored β c.hidden (blend e c π₀ π) (blend e c B.side χ) τ
      (∑ g, amounts B D g) (∑ g, weights B D g)
      H ((chain z.base U₀ δ₀ l₀).trans A₀) Z₀ q K) :
    let X := Z₀.map (e.trans ε₀) ++ (slots.positions l₀).reverse
    let N := physical (contactForm slots B U D l₀ (Pad e (forestForm H A₀)))
    X.Nodup ∧ Regular (corner N X) ∧
      ∀ R : Matrix Y₀ Y₀ F, Principal X N R →
        R.submatrix (e.trans ε₀) (e.trans ε₀) = physical K :=
  (z.compiled slots a u _).principal b.operator b.confined.one v

end Ledger
end NR53.Wedge.Spin.Deferred
