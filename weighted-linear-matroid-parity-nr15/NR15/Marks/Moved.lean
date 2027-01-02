import NR15.Marks.Truth
import NR15.Flag.MZAccess
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marks

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

open NR53.Wedge.Spin.Crop NR15.Flag.Macro.Migrate
variable {e : Fin n ≃ Fin n} {ξ : Upper (Fin n)}

theorem axes_shift (e : Fin n ≃ Fin n) (t₀ : Reprice.Task (Ordinary.Name p S₀) n)
    (X Y : Selection p) :
    axes (layout (shift e t₀)) X Y = e ⁻¹' axes (layout t₀) X Y := by
  ext i
  change (∃ j ∈ X ∆ Y, ∃ b, e.symm ((layout t₀).leg (j,b)) = i) ↔
    ∃ j ∈ X ∆ Y, ∃ b, (layout t₀).leg (j,b) = e i
  simp only [Equiv.symm_apply_eq]

theorem shift_checked (h₀ : Checked t₀ c z w Δ) (h₁ : UpperFrame e.toEmbedding c ξ) :
    Checked (shift e t₀) ξ z w (e ⁻¹' Δ) := by
  intro i y b
  obtain ⟨m,x,g⟩ := h₀ i y b
  let j := (layout t₀).leg (i,b)
  change e (e.symm j) ∈ Δ ∧ e.symm j ∈ ξ.zone ∧ e.symm j ∉ ξ.hidden
  refine ⟨by rw [e.apply_symm_apply];exact m,?_,?_⟩
  · apply h₁.full.mem.mpr
    change e (e.symm j) ∈ c.zone
    rwa [e.apply_symm_apply]
  apply mt h₁.hidden.mp
  change e (e.symm j) ∉ c.hidden
  rw [e.apply_symm_apply]
  exact g

theorem shift_minimal
    (h : Checked t₀ c z w (axes (layout t₀) (oldMark p z) (oldMark p w)))
    (h₁ : UpperFrame e.toEmbedding c ξ) :
    Checked (shift e t₀) ξ z w (axes (layout (shift e t₀)) (oldMark p z) (oldMark p w)) := by
  rw [axes_shift]
  exact shift_checked h h₁


end NR15.Marks
