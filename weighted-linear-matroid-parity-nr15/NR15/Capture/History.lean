import NR15.Root.MdCover
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open scoped Classical
variable {R : Set (Fin n)} {i j : Fin n}

theorem remote_chain₂ (v : Synced (.refl _) B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g)) (l : List V) :
    Remote (Ledger.chain B U D l) c.hidden := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons g l ih =>
    have y : B.area g ⊆ c.hidden := fun i h => (v.hidden i).mpr ⟨g,h⟩
    exact (((u g).remote.chain (v.valid g).held.remote).more y).chain ih

theorem History.remote (v : History f k c ρ π χ E η δ) :
    Remote E c.hidden := by
  induction v with
  | base => exact fun _ _ _ => rfl
  | atop s _ _ h _ _ z _ ih =>
    exact (ih.more (z.below s.zone h)).chain (remote_chain₂ h s.off _)


end NR53.Wedge.Spin.Deferred.Nested
