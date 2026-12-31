import NR53.PivotTransfer
import NR53.WideLabUpperFace

/-! The semantic invariant of a deferred scalar row. It remains meaningful even when the vacuum coefficient is zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Module Skew Wedge Wedge.Spin Wedge.Spin.Deferred
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n m : ℕ}
  {S T T' : Selection r} {J K V Y : Selection p} {a : Layout p S n}
  {A : Mat F r p} {H : Form F (Fin n → F)}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {X Z : List (Fin n)} {i : Fin n}
  {τ : Reprice.Task (Ordinary.Name p S) m} {e : Fin m ↪ Fin n}

def Represents (A : Mat F r p) (J : Selection p) (S : Selection r)
    (a : Layout p S n) (u : Ext F (Fin n → F) →ₗ[F] F) :=
  ∀ V T, T ⊆ S → ∀ X : List (Fin n), X.Nodup → {i | i ∈ X} = a.domain V T →
    (u (term F X) ≠ 0 ↔ Completed A (J ∆ V) T)

def scalarRow (H : Form F (Fin n → F)) : Ext F (Fin n → F) →ₗ[F] F :=
  vac.toLinearMap.comp H.C

theorem BaseForm.represents (b : BaseForm A J S a (physical H)) :
    Represents A J S a (scalarRow H) := by
  intro V T h X m d
  rw [← b.test V T h,← d,← Layout.corners]
  exact pf_test m

theorem Represents.canonical (b : Represents A J S a (scalarRow H)) (y : Completed A J S) :
    BaseForm A J S a (physical H) := by
  refine ⟨y,H.table_alt _,?_⟩
  intro V T h
  rw [← b V T h (a.used V T) (a.fresh _ _) rfl]
  change NonsingularOn (physical H) {i | i ∈ a.used V T} ↔ _
  rw [← Layout.corners]
  exact (pf_test (a.fresh _ _)).symm

end NR53.Branched
