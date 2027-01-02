import NR15.Labels.Select
import NR53.PivotMeaning
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}

variable [DecidableEq F]
theorem physical (v : BaseForm A J S a M) (u : T ⊆ S) (e : X.Perm (a.order V)) :
    Height.Feasible M (X++a.cuts T) ↔ Completed A (J ∆ V) T := by
  have k : (X++a.cuts T).Perm (a.used V T) := e.append_right _
  have w : (X++a.cuts T).Nodup := k.nodup_iff.mpr (a.fresh ..)
  have s : {i | i ∈ X++a.cuts T} = a.domain V T := Set.ext fun _ => k.mem_iff
  rw [Height.Feasible,and_iff_right w,Layout.corners,s]
  exact v.test V T u

theorem closed (v : BaseForm A J S a M) (e : X.Perm (a.order V)) :
    Height.Feasible M X ↔ Completed A (J ∆ V) S := by
  have u : a.cuts S = [] := by
    rw [← List.length_eq_zero_iff,a.cuts_length,sdiff_self]; rfl
  simpa [u] using physical v (Subset.refl _) e

theorem fixed {q₀ : Fin n → ℤ} (f : NR53.Feasible A w L J S) (q : Rates a J w L ρ)
    (v : BaseForm A J S a M) (d : Aligned a α) (e : Built b α π s q₀ P B) :
    ∀ X, Pick α X → Height.Feasible M X → 0 ≤ weight ρ X := by
  intro X u y
  obtain ⟨V,g⟩ := select d e u
  have m := f.fixed ((closed v g).mp y)
  rw [show weight ρ X = weight ρ (a.order V) from (g.map ρ).sum_eq,q.fee,fee_sum];omega


end NR15.Labels
