import NR53.WideLabBoardBound

/-! Simultaneous restoration of the true dictionary after one compulsory pivot. -/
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

open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

variable {d : Desk F} {w₀ : J → Desk F}

variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}

open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}

abbrev Output (F : Type) := Flip.Board F × Mem Bool × Flip.Board F

structure Flipped (o : Output F) (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (d : Desk F) (l : List V) (Z : List (Fin m)) (G : Form F (Fin (span n) → F))
    (K : Form F (Fin m → F)) (s : Fin m → ℤ) : Prop where
  contact : Flip.Correct (o.1,o.2.1) (physical G) (inputColor d.screen B D)
    (wholeList e B l Z)
  board : Flip.Encodes o.2.2 (physical K) (finalColor d.screen B D l e Z)
  signs : Branched.signs (finalColor d.screen B D l e Z) = twist Z s

set_option maxHeartbeats 2000000 in
theorem Shelved.rescue [NeZero n]
    (v : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (a : Upper.Build r₀ c ρ π τ χ Q A₀)
    (g : Synced e B D c ρ π χ) (t : CutList l₀)
    (q : Verified x C (Recording.label τ₁) B.side) (z : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C (Recording.label τ₁) d₀ γ U)
    (m₁ : Matched x (Recording.label τ₁) B.side)
    (y : Flip.Encodes board₀ C (rowBits n r))
    (f : Hidden.Ticket n r η N x (tables n r D₀ H₀ x) board₀)
    (h₀ : Closing d e B D k σ (forestForm H A₀)) (color : signs σ = χ)
    (step : k+1 ≤ 64*η^12)
    (rank : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12)
    (u : 0 < δ) (p : ∀ i : Fin m, mask i.val = true ↔ i ∈ Z₀)
    (j : Restored β c.hidden (blend e c π₀ π) (blend e c B.side χ) τ
      (∑ g, amounts B D g) (∑ g, weights B D g)
      H ((chain v.base U₀ δ₀ l₀).trans A₀) Z₀ π₁ K₁) :
    let a := tables n r D₀ H₀ x
    Permit n r η N x a board₀ d mask δ ∧
    Flipped (rescued n r x a board₀ d mask) e B D d l₀ Z₀
      (contactForm B.sockets B U D l₀ (Pad e (forestForm H A₀))) K₁
      (blend e c B.side χ) := by
  obtain ⟨l,p₀,p₁⟩ := v.pivoted B.sockets t.nodup h₀.valid a j
  have r₁ := h₀.output t v.original q z b w m₁ y f
  have r₂ := h₀.correct t p r₁ l p₀
  exact ⟨⟨h₀.invoice t u f step rank,h₀.costs t r₂ u f.positive rank⟩,r₂,
    h₀.checkout r₂ p₁,h₀.final_signs g color _ _⟩

end Ledger
end NR53.Wedge.Spin.Deferred
