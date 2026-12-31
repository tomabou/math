import NR53.WideLabBoardMarkers

/-! After the joint pivot the surviving colors have exactly the signs of the restored dictionary. -/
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

theorem bypass (o : Bool) (v : ∀ g, B.legal g (D g))
    (p : ∀ g, i ∉ B.area g) (t : Fin (span n) → Bool) :
    adjusted B D o t (original n i) = t (original n i) := by
  have u : original n i ∉ Set.range (position B D o) := by
    rintro ⟨g,w⟩
    have h : seat B D o g = i := (original n).injective w
    apply p g
    rw [← h]
    cases o
    · exact B.mem g
    exact (v g).held.current
  have a : original n i ∉ Set.range (B.fresh o) := by
    rintro ⟨g,h⟩
    exact disjoint_slots o (B.axis g) ⟨i,h.symm⟩
  simp [adjusted,stepColor,retire,u,sendTo,a]

theorem Closing.input_signs (h₀ : Closing d e B D k σ H)
    (h : Synced e B D c ρ π χ) (v : signs σ = χ) :
    signs (inputColor d.screen B D ∘ e.trans (original n)) = blend e c B.side χ := by
  funext i
  by_cases w : i ∈ c.hidden
  · obtain ⟨g,p⟩ := h.all i w
    rw [blend,ite_eq_left w]
    exact (h₀.input_color _ _ p).symm
  have a : ∀ g, e i ∉ B.area g := fun g p => w ((h.hidden i).mpr ⟨g,p⟩)
  change (if inputColor d.screen B D (original n (e i)) then (1:ℤ) else -1) = _
  rw [inputColor,bypass false h.valid a,stageColor,bypass true h.valid a,
    h₀.table.lit_original,h₀.table.lit_at,blend,ite_eq_right w]
  exact congrFun v i

def finalColor (x : Window F) (B : Base V n) (D : V → Act F n)
    (l : List V) (e : Fin m ↪ Fin n) (Z : List (Fin m)) :=
  switched (inputColor x B D) (wholeList e B l Z) ∘ e.trans (original n)

theorem Closing.final_signs (h₀ : Closing d e B D k σ H)
    (h : Synced e B D c ρ π χ) (v : signs σ = χ) (l : List V) (Z : List (Fin m)) :
    signs (finalColor d.screen B D l e Z) = twist Z (blend e c B.side χ) := by
  rw [← h₀.input_signs h v]
  funext i
  by_cases t : i ∈ Z <;>
    cases u : inputColor d.screen B D (e.trans (original n) i) <;>
    simp only [Branched.signs,finalColor,Function.comp_apply,switched,twist,real_iff,t,u] <;> simp

end Ledger
end NR53.Wedge.Spin.Deferred
