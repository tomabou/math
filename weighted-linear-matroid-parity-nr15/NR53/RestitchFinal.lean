import NR53.RestitchMarks
import NR53.LiningWalk

/-! The final order is a bounded permutation of precisely the retained axes. Each completed portion of the forest inherits both local tests in this order. -/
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

open Front.Look
variable {base : Mem ℕ}

structure Numbered (x : Refill.File F) (n : ℕ) (base : Mem ℕ) : Prop where
  num : Numbering n base
  chosen : ∃ ρ, Ordering x n ρ ∧ Respects Set.univ (ρ x.count) base

theorem Numbered.priority (s : Numbered x n base) : Priority x n := by
  obtain ⟨_,h,_⟩ := s.chosen
  exact h.priority

theorem Numbered.beginPart (s : Numbered x n base)
    (u : Certified x x.count X j q) (pivot : Bool) (t : ℕ) :
    Marked base pivot t q (x.pile n x.count) X j := by
  obtain ⟨ρ,g,r⟩ := s.chosen
  exact u ρ g le_rfl base (fun i _ j _ => r i (Set.mem_univ _) j (Set.mem_univ _))
    q _ (fun _ _ => rfl) (fun _ _ => Pile.Same.refl _) pivot t

end NR53.Branched.Restitch
