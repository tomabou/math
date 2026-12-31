import NR53.WideLabDocketBelow
import NR53.WideLabUpperTapeInside

/-! A cut site still has the identity local form, even underneath subsequent upper lifts. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

variable {g₁ g₂ : V} {h₁ : ℕ}

open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

variable {v₀ v₁ : Extension F}

variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}

variable {w₁ d₁ t₁ : ℤ}

open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

variable {n₀ : Notice F}

open Postorder.Split.Pages

variable {u₂ u₃ : Stubs F}

variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}

variable {r₀ : Bool} {χ₁ τ₁ : Fin m → ℤ} {Q : FamilyOut F (Fin m)}
    {X₁ : Upper (Fin m)} {β : Spin.Structure (Fin m)}

theorem clear_site
    (w : Upper.Kept κ₁.Known r₀ t x₀ ρ π₁ τ₁ χ₁ Q A₀)
    (g : FitsInside x₀.full A₀ (physical H)) (r : x₀.Site z₂ α) :
    ∀ i ∈ α.zone, ∀ j ∈ α.zone,
      physical (form (LinearEquiv.refl _ _)) i j = physical H i j := by
  induction w with
  | real _ => exact False.elim r
  | cut =>
    obtain ⟨_,e⟩ := r
    subst α
    exact fun i u j v => g i j ⟨u,v⟩
  | merge l s d a b =>
    obtain ⟨p,q⟩ := g.join l.clean.build.confined s.clean.build.confined d
    exact Or.elim r (a p) (b q)
  | raise l _ _ _ _ _ cross _ _ _ _ h => exact h (l.clean.build.down g cross) r
  | adjust _ _ _ h => exact h g r

theorem whole_blank
    (z : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
    (v : Synced e B D x₀ ρ π₁ χ₁)
    (w : Upper.Kept κ₁.Known r₀ t x₀ ρ π₁ τ₁ χ₁ Q A₀)
    (g : FitsInside x₀.full A₀ (physical H)) :
    ∀ g, ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      physical (form (LinearEquiv.refl _ _)) i j = physical H i j := by
  intro h
  obtain ⟨l,a,q,j⟩ := v.hit h
  have z₀ : (Γ h).zone = a.zone := by
    rw [z.zone]
    exact Set.ext j.zone
  rw [z₀]
  exact clear_site w g q

end NR53.Wedge.Spin.Deferred.Ledger.Masks
