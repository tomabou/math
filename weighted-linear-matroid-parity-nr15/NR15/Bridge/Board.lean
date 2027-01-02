import NR15.Bridge.Include
import NR15.Labels.Result
import NR53.LapwingTableChange
import NR53.TieLabGaugeTrim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}

theorem board (u : Spin.physical (forestForm H B) =
    transport G (Spin.physical ((forestForm H₀ B₀).pull φ))) :
    forestForm H B = (forestForm H₀ B₀).pull (φ.comp (colsMap G)) := by
  have h := Spin.Deferred.Ledger.pull_columns ((forestForm H₀ B₀).pull φ) G
  exact Contacts.physical_unique (u.trans h.symm)

theorem line (h : (mat B₀).comp φ = φ.comp W)
    (c : Pulls D (mat B) (Gauge.relabel W G)) :
    (φ.comp (colsMap D)).comp (mat B) = (mat B₀).comp (φ.comp (colsMap G)) := by
  rw [← LinearMap.comp_assoc _ φ,h]
  apply LinearMap.ext
  intro v
  exact congrArg φ (c v)

theorem narrow {q' : Fin n → ℤ} (h : Repair.Carries q' q D) :
    Narrow (colsMap D) q q' := by
  intro i j u
  exact h i j ((congrFun (colsMap_axis D i) j) ▸ u)


end NR15.Bridge
