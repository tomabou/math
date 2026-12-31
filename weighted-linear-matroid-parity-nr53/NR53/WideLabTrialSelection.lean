import NR53.WideLabTrialColumn
import NR53.WideLabRedoResult
import NR53.WideLabLedgerSelected

/-! The interval queries drive the same adaptive execution as the deterministic selector. -/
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

open Wedge.Recover
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {tags : Finset (Fin p₁)} {sample : Ext F (Fin m → F)}

theorem blend_moved (m : Upper.Align.Motion c a₁) :
    blend e c p π = blend e a₁ p π := by
  funext i
  simp only [blend,m.props.2.1]

theorem Shelved.replay (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (g : FitsInside c.full A₀ (physical (forestForm H A₀)))
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (x' : c.uniform χ) (y : ∀ g, (γ g).uniform B.side) (leg : Legal τ χ H)
    (ev : Every (remnant e B D P) Set.univ tags sample)
    (nz : vac ((forestForm H A₀).C sample) ≠ 0)
    (key : footprint (τ₀ ∘ e) tags = Δ)
    (r : UpperAnswers z κ π χ (forestForm H A₀) top r₃ r₄ Δ)
    (s : LowerAnswers z bottom time r₃ r₄ Δ)
    (mov : Upper.Align.Motion c a₁)
    (f : Sequence Γ top bottom time 0 0 a₁ β univ)
    (start : r₃.Start Δ 0 β.zone (blend e c π₀ π)) :

    let π' := blend e c π₀ π
    let s' := blend e c B.side χ
    β.uniform s' ∧ ∃ Z q K₁,
      Restored β a₁.hidden π' s' τ (∑ g, amounts B D g) (∑ g, weights B D g) H
        ((chain z.base U₀ δ₀ l₀).trans A₀) Z q K₁ ∧
      (∀ i, i ∈ Z ↔ i ∈ Δ) ∧
      Saved r₃ β (twist Z π') q (twist Z s') (physical K₁) ∧
      Marks r₃ r₄ 0 β.nodes β.zone (twist Z s') := by
  have h' := h.moved mov
  have b' := mov.keeps F b
  have g' : FitsInside a₁.full A₀ (physical (forestForm H A₀)) :=
    fun i j f => g i j ((mov.props.2.2.2.1 i j).mpr f)
  have v := z.finish h' b' g' o a t r s f
  have w := b'.clean.build
  have a := f.filled.oriented w.separate ((mov.props.2.2.2.2.2 _).mp x')
    (fun g => (z.shape g).uniform (y g)) (h'.hinged w z.original.odd o π₀)
  rw [blend_moved mov] at start
  obtain ⟨_,Z,q,_,_,_,_,_,_,K₁,_,t,p,j,m⟩ :=
    v.restore (blend_odd z.original.odd o e a₁) f.filled.off a leg ev nz key start
  dsimp only
  rw [blend_moved mov,blend_moved mov]
  exact ⟨a,Z,q,K₁,t,p,j,m⟩

end Ledger
end NR53.Wedge.Spin.Deferred
