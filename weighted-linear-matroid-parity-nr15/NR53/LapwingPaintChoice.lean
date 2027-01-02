import NR53.LapwingVisibleReads
import NR53.PivotColor

/-! A visible pair reads its current side. A hidden pair reads the saved side at the original axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

variable {o : Atlas F V n r p}

open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop}
open Ordinary Substitute.Pool
variable {addr₀ : Addr} {t₀ : Fin m → Bool} {Δ : Set (Fin m)}
  {w₀ : ℕ} {label : Fin p → Prop}

def Atlas.Lit (o : Atlas F V n r p) (J : Selection p) (label : Fin p → Prop) : Prop :=
  ∀ i, i ∈ J ↔ if i ∈ o.visible then label i
    else o.base.side ((Branched.layout o.task).leg (i,false)) = 1

theorem Atlas.Lit.transport
    (u : o.Lit J (fun i => t₀ ((Branched.layout τ).leg (i,false)) = true))
    (act : o.Reads J τ Δ K)
    (f : ∀ i, label i ↔ switched t₀ (Z++W) ((Branched.layout τ).leg (i,false)) = true)
    (r₁ : ∀ j, j ∈ Z ↔ j ∈ Δ)
    (off : ∀ i, (Branched.layout τ).leg (i,false) ∉ W) :
    o.Lit K label := by
  intro i
  rw [act i,u i]
  by_cases h : i ∈ o.visible
  · simp only [h,ite_true,and_true,f i,switched,List.mem_append,off,or_false,r₁]
    by_cases m₀ : (Branched.layout τ).leg (i,false) ∈ Δ <;>
      cases t₀ ((Branched.layout τ).leg (i,false)) <;> simp [m₀]
  simp [h]

theorem Atlas.Lit.same {label' : Fin p → Prop} (u : o.Lit J label)
    (h : ∀ i, label i ↔ label' i) : o.Lit J label' := by
  rw [← funext (fun i => propext (h i))]
  exact u

end NR53.Wedge.Spin.Deferred.Ledger
