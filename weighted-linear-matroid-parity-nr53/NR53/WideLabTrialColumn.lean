import NR53.WideLabColumnsDoors
import NR53.WideLabTrialFinish

/-! The physical record positions follow from the actual entrance and current upper masks, even when several virtual branches have the same first surviving ancestor. -/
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

open Columns
def Base.rank (B : Base V n) (g : V) := (B.axis g).val

theorem Shelved.directory (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀) :
    Directory Γ j₁ B.rank where
  axis g := by rw [z.zone];exact z.base.mem g
  eq g h p := by rw [z.zone] at p;exact z.base.eq (z.base.mem g) p
  inj _ _ p := B.injective (Fin.ext p)

variable {door : V → ℕ}

theorem Synced.moved (h : Synced e B D c ρ π χ)
    (r : Upper.Align.Motion c a₁) : Synced e B D a₁ ρ π χ := by
  refine ⟨h.valid,?_,?_⟩
  · intro g
    obtain ⟨l,b,u,v⟩ := h.hit g
    exact ⟨_,_,(r.props.2.2.2.2.1 _ _).mp u,v⟩
  rw [← r.props.2.1]
  exact h.all

theorem Shelved.column (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (count : κ.count = c.nodes) (f : First κ j₁ door)
    (tim : ∀ l a, c.Site l a → ∀ g, j₁ g ∈ a.zone → time g = l) :
    ∃ d a, Upper.Align.Motion c d ∧
      Sequence Γ (post Γ door) (inset Γ door B.rank) time 0 0 d a univ ∧
      post Γ door c.nodes = a.nodes := by
  have tags : Columns.Sites Γ B.rank time (Columns.lookup Γ B.rank) c := by
    intro l a v
    obtain ⟨g,p⟩ := h.cover b.clean.build _ _ v
    have e₀ : a.zone = (Γ g).zone := by
      rw [z.zone]
      exact Set.ext (fun i => (p.zone i).symm)
    exact ⟨g,e₀,tim l a v g (by rw [e₀]; exact z.directory.axis _),
      (z.directory.lookup_eq e₀).symm⟩
  obtain ⟨d,a,S,m,u,v⟩ := z.directory.index f ⟨_,_,_,_,_,_,_,b⟩ tags count
     (fun g => (h.hidden _).mpr ⟨g,z.base.mem g⟩)
  have m₀ := u.filled.all z (h.moved m)
  subst S
  exact ⟨d,a,m,u,v⟩

end Ledger
end NR53.Wedge.Spin.Deferred
