import NR15.Labels.Result
import NR53.LapwingWordMove
import NR53.TieLabRecovery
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

theorem preserved (z : BasisMove a G) (j : X.Perm (a.order V)) :
    Internal (fun i => i ∈ ({k | k ∈ X.reverse} : Set (Fin n))) G := by
  intro i k w
  rcases z.group i k w with rfl|⟨k,b,t,rfl,rfl⟩
  · rfl
  apply propext
  simp only [Set.mem_setOf_eq,List.mem_reverse,j.mem_iff,Labels.leg]

theorem nonzero (z : BasisMove a G) (j : X.Perm (a.order V))
    (l : Ext F (Fin n → F) →ₗ[F] F) :
    l (Wedge.push (colsMap G) (term F X.reverse)) ≠ 0 ↔ l (term F X.reverse) ≠ 0 := by
  have s := preserved z j
  have k := List.nodup_reverse.mpr (j.nodup_iff.mpr (legs_nodup a.pair (nodup_toList _) _))
  refine ⟨pushed_nonzero (u₀:=l) s k rfl, ?_⟩
  intro h
  apply pushed_nonzero (u₀:=l.comp (Wedge.push (colsMap G)).toLinearMap)
    (internal_inverse s) k rfl
  change l (Wedge.push (colsMap G) (Wedge.push (colsMap (G⁻¹ : Matrix (Fin n) (Fin n) F))
    (term F X.reverse))) ≠ 0
  rw [undo_word z.unit]
  exact h


end NR15.Bridge
