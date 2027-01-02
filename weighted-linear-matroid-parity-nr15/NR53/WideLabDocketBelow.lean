import NR53.WideLabDocketStrict
import NR53.WideLabDocketCut

/-! Complete the lower answer hypotheses for the tagged archive. -/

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

variable (v : Registered n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ U₁
    l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
include v

theorem Registered.low_answers (eq : physical H₀ = C.submatrix e e)
    (card : ∀ g, Crop.StoredCard (Probe (orderTag n ω) ξ B.side C) (base g) τ₀ (P g)
      (B.area g) (B.axis g) ξ (B.price g) B.side (γ g) (U₁ g))
    (blank : ∀ g, ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      physical (form (LinearEquiv.refl _ _)) i j = physical H i j) :
    LowerAnswers z₃ (inset Γ (x₁.door ∘ B.rank) B.rank) (restoredTime n₀ j₁)
      (sessionAt n₀ m c₀ c₁ x y) (n₀.grade r p) Δ := by
  refine z₃.lower_answers (whereAt:=fun t => displace x₁ (κ.1+t))
    v.close.valid v.all (v.cut_answers z₃) blank eq card ?_ (fun _ _ => v.strict)
  intro g i h
  have b : base g+i ∈ Agenda.packet γ base g :=
    mem_packet.mpr ⟨Nat.le_add_right _ _,Nat.add_le_add_left h.le _⟩
  rw [v.maps.files.below b,(remap_position z₃ _).2,Nat.add_sub_cancel_left]
  rfl

end NR53.Wedge.Spin.Deferred.Ledger.Masks
