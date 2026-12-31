import NR53.WideLabTrailOrder
import NR53.WideLabShortSignal
import NR53.WideLabTrailBlocks
import NR53.WideLabShortThin

/-! The replacement mask survives enumeration and axis restriction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D d : ℕ}
open Contacts.Remap
variable {m U K i k : ℕ}

/-! The contracted heavy chains use the same sampled masks as the adaptive pass. -/
theorem Eligible.sampled_mask (g : Eligible x M D Z)
    (b : k < x.notes.1) (y : i < x.width) :
    i ∈ (passOf x.operand).1.shape.area k ↔
      (x.job.flags (Runs.tip x.notes k)).2.2.2.2 i = true := by
  let w := (passOf x.operand).1
  have u : k < w.count := b
  have j : i < w.width := y
  have p := Postorder.in_mask u (Equiv.refl (Fin w.width)) ⟨i,j⟩
  change i ∈ w.shape.area k ↔ (w.flags k).2.2.2.2 i = true at p
  obtain ⟨e,a⟩ := g.valid.result.1.runs
  have c : Postorder.Split.cut x.notes (k+1) = Postorder.Split.cut x.notes k + (len x.notes k + 1) := a.next k b
  have d : Runs.tip x.notes k = Postorder.Split.cut x.notes k + len x.notes k := by unfold Runs.tip;omega
  have m : (w.flags k).2.2.2.2 = (x.job.flags (Postorder.Split.cut x.notes k+len x.notes k)).2.2.2.2 :=
    a.area k b
  rw [d,← m]
  exact p

end Wave

end NR53.Branched.UpperFile
