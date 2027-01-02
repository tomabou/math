import NR53.WideLabSurveyVisible
import NR53.RestitchWitness

/-! Every visible slot is written by this session. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
variable {Z W : List (Fin n)} {cut len : ℕ → ℕ} {cnt : ℕ} {b : Bool}
  {A : Form F (Fin n → F)} {Y : Postorder.Job F} {u : Fin n ≃ Fin Y.width}
  {lag : Grid ℤ}
open Refill.TraceRun
variable {V : Form F (Fin n → F)}

open Spin.Deferred

theorem shown_upper {ρ : Fin n → Fin n} {c : Upper (Fin n)}
    (w : Upper.Taped (WrittenAt σ) b o c ρ π q s P₀ B)
    (a : o ≤ k) (h : k < o+c.nodes) : Appears σ k c.zone := by
  induction w with
  | real r => exact occurs r a h
  | cut => rw [Upper.nodes] at h; omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ _ u v =>
    rw [Upper.nodes,← Nat.add_assoc] at h
    by_cases t : k < o+α.nodes
    · exact (u a t).more Set.subset_union_left
    exact (v (Nat.le_of_not_gt t) h).more Set.subset_union_right
  | @raise o α _ _ _ _ _ _ _ _ _ _ _ _ _ y _ _ _ _ _ _ e u =>
    rw [Upper.nodes,← Nat.add_assoc] at h
    by_cases t : k < o+α.nodes
    · exact u a t
    rw [show k = o+α.nodes by omega]
    exact ⟨_,Set.Subset.rfl,_,_,_,_,_,_,_,y,e⟩
  | adjust _ _ _ u => exact u a h

end NR53.Branched.Restitch
