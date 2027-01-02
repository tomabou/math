import NR53.WideLabCartonStrata
import NR53.WideLabChainStrict
import NR53.WideLabAgendaOrder

/-! Combine the two archives into one consistent postorder layout. -/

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

open Branched.Rescan.Period Phys Reader Front
variable {x₂ : Cabinet F} {a₂ : Tables} {b₀ : Flip.Board F} {y₁ : Bound.Reentry F}
  {o₁ : Mem Bool × Ledger.Output F} {u₄ : Ids}

variable {b₂ : Carton F}

theorem Carton.bound
    (s : b₂.dim = m)
    (v : Agenda.Source b₂.orders B γ j₁ b₂.upper.source.tape b₂.tape base)
    (u : Strata b₂.high m r) (w : Strata b₂.low n p)
    (a : ∀ i : Fin m, b₂.old i.val = (e i).val)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ)
    (hi : Reduce.Peel.Wide m b₂.upper.source.tape)
    (lo : SoundRows (Hidden.area n b₂.tables) b₂.tape)
    (d : Depth b₂.tape B γ base)
    (z : ∀ g, B.area g ⊆ Set.range e) (f : B.side = tones n p) :
    Binding b₂.raw r p e B j₁ γ base b₂.upper.source.tape b₂.tape Δ := by
  have r₁ := (high_watches v).1
  have r₂ : Fenced b₂.low γ base :=
    fenced (z:=archiveJob b₂.tape) v.record.ends (fun g => (v.ends g).1)
  have l₁ : Pegged b₂.high b₂.upper.source.tape := rfl
  have l₂ : Pegged b₂.low b₂.tape := rfl
  have pass := v.routing u w l₁ l₂ r₁ r₂
  have width : b₂.raw.span = m := s
  refine ⟨s.symm,⟨pass,?_,w,?_⟩,a,l₁,l₂,hi,
    fun i h => (lo i h).2.1,z,f,r₁,(low_watches s a y).1,d,
    fun _ r => strict_range r l₂ r₂ v⟩
  · rw [width]
    exact u
  intro i h
  rw [width] at h
  change b₂.old i < n
  rw [a ⟨i,h⟩]
  exact Fin.isLt _

end NR53.Wedge.Spin.Deferred.Ledger.Masks
