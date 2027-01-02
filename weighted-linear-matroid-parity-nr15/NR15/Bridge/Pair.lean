import NR15.Bridge.Board
import NR15.Bridge.Real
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

structure Link (a : Layout p T n) (e : Fin n ↪ Fin m)
    (φ : (Fin n → F) →ₗ[F] (Fin m → F)) (G D : Matrix (Fin n) (Fin n) F)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (H : Form F (Fin n → F)) (H₀ : Form F (Fin m → F)) : Prop where
  lift : Lifts φ e a
  basis : BasisMove a G
  eq : (φ.comp (colsMap D)).comp (mat B) = (mat B₀).comp (φ.comp (colsMap G))
  form : Spin.physical (forestForm H B) =
    transport G (Spin.physical ((forestForm H₀ B₀).pull φ))

theorem Link.test (z : Link a₁ e φ G D B B₀ H H₀)
    (u : Built b₀ α₀ π₀ q₀ s₀ P₀ B₀) (v : Built b α π q s P B)
    (m₀ : Spin.physical (forestForm H₀ B₀) = N₀)
    (s' : Height.Away α₀ Z₀) (j : X.Perm (a₁.order V)) :
    read H₀ H (φ.comp (colsMap D)) Z₀ (Height.raw B X) ≠ 0 ↔
      Height.Feasible N₀ (X.map e ++ Z₀) := by
  have f := apply_read (Z₀:=Z₀) u.operator u.confined.one v.operator v.confined.one
    _ z.eq (board z.form) (term F X.reverse)
  rw [Height.raw,f,through,← Height.outside u m₀ s']
  let y := ((Height.observe H₀ Z₀).comp B₀.toLinearMap).comp (Wedge.push φ).toLinearMap
  refine (nonzero z.basis j y).trans ?_
  have k (i : Fin n) (h : i ∈ X.reverse) : i ∈ Set.range a₁.leg := by
    obtain ⟨k,_,b,rfl⟩ := a₁.real.mp (j.mem_iff.mp (List.mem_reverse.mp h))
    exact ⟨_,rfl⟩
  change Height.observe H₀ Z₀ (B₀ (Wedge.push φ (term F X.reverse))) ≠ 0 ↔ _
  rw [z.lift.word k,List.map_reverse]
  rfl


end NR15.Bridge
