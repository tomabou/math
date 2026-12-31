import NR53.WideLabLedgerFilled
import NR53.DunlinRealRow
import NR53.DunlinPairBoth

/-! The visible part of an upper exchange is closed on every pair of the filled forest, irrespective of the pin orientation in each cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}

variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

variable {i₀ : Fin m} {δ₀ : Fin n → ℤ} {d₀ : ℕ} {L₀ : Prices r d₀}
  {costs : Fin p₁ → ℤ} {K₀ K₁ : Selection p₁}

open Phys Phys.Reader Refill
variable [DecidableEq V] {Γ : V → Spin.Structure (Fin m)} {β : Spin.Structure (Fin m)}
  {S₀ : Finset V} {root : Fin m → Fin m} {Z₀ : List (Fin m)}

theorem none_closed {α : Spin.Structure (Fin m)}
    (r : ∀ i ∈ α.zone, i ∉ Z₀) : α.Closed Z₀ := by
  induction α with
  | void => trivial
  | pair i j =>
    exact iff_of_false (r i (by simp [Structure.zone])) (r j (by simp [Structure.zone]))
  | merge _ _ a b => exact ⟨a (fun i q => r i (.inl q)),b (fun i q => r i (.inr q))⟩
  | stretchBy _ _ a => exact a r

theorem hidden_child {b : Upper (Fin m)} (s : Disjoint c.zone b.zone)
    (m : k ∈ c.zone) : k ∈ c.hidden ∪ b.hidden ↔ k ∈ c.hidden :=
  or_iff_left (fun e => Set.disjoint_left.mp s m (b.hidden_subset e))

theorem Filled.visible_closed (a : Filled Γ c β S₀) (d : c.Separate)
    (h : c.Changed ρ φ Y) (y : ∀ i ∈ c.zone, i ∈ Z₀ ↔ i ∈ Y ∧ i ∉ c.hidden) :
    β.Closed Z₀ := by
  induction a with
  | real α =>
    have v : α.Closed Y := h
    exact v.replace (fun i m => by rw [y i m];simp [Upper.hidden])
  | @cut l γ g e =>
    apply none_closed
    intro i m v
    have t : i ∈ γ.zone := e.symm ▸ (show i ∈ (Γ g).zone from m)
    exact ((y i t).mp v).2 t
  | merge _ _ _ a b =>
    rw [Upper.Separate] at d
    refine ⟨a d.1 h.1 ?_,b d.2.1 h.2 ?_⟩
    · intro i m
      rw [y _ (.inl m),Upper.hidden,hidden_child d.2.2 m]
    · intro i m
      rw [y _ (.inr m),Upper.hidden,Set.union_comm,hidden_child d.2.2.symm m]
  | rise _ a => exact a d h y

end NR53.Wedge.Spin.Deferred.Ledger
