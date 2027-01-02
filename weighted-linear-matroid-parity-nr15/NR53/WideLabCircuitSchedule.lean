import NR53.WideLabCircuitSeries

/-! The nested contraction through every delayed leaf is computed with one contact form. No regularity of a single local step is needed. -/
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

def components (slots : Slots V ε) (B : Base V m) (U : V → Op)
    (D : V → Act F m) (g : V) : Circuit.Part F Y₀ :=
  gate ε (B.axis g) (D g).pin (slots.dst g) (slots.src g) (D g).map (D g).form (U g)

def united (slots : Slots V ε) (B : Base V m) (U : V → Op)
    (D : V → Act F m) (l : List V) :=
  Circuit.Part.series (components slots B U D) l

theorem schedule (slots : Slots V ε) (h : l₀.Nodup) (B₀ : Base V m)
    (u : ∀ g, U₀ g 1 = 1) (op : ∀ g, Spin (U₀ g))
    (δ₀ : V → Act F m) (A : Form F (Fin m → F)) :
    let Q := united slots B₀ U₀ δ₀ l₀
    Route ε A (chain B₀ U₀ δ₀ l₀) (Q.add (Pad ε A))
      (slots.positions l₀) ((Crop.take F ε).comp Q.transfer) := by
  induction l₀ with
  | nil =>
    dsimp only [united]
    rw [Circuit.Part.series_nil]
    exact Route.start _ _
  | cons g l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    obtain ⟨c,d⟩ := slots.vacant a
    have v := (ih b).attach (B₀.axis g) (δ₀ g).pin (δ₀ g).map (δ₀ g).form
      (u g) (op g) (slots.newDst g) (slots.newSrc g) (slots.apart g g) d c
    dsimp only [united]
    rw [Circuit.Part.series_cons]
    exact v

end Ledger
end NR53.Wedge.Spin.Deferred
