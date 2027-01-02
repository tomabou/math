import NR53.StreakWalk
import NR53.PrefixCell

/-! The cumulative fields survive every constituent of a movement, including fused resizes and pops. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys.Roll Phys.Reader.Collect

theorem stored_sums (i : Fin n) (r : Pile.Sums i.val (piles n x i)) :
    Pile.Sums i.val (w.stored i) := by
  rw [stored,Save.record]
  split
  · exact r.resize _
  rw [Save.update]
  split
  · exact r.add _ _ _ _
  split
  · exact r.resize _
  exact r

theorem step_sums (i : Fin n) (r : Pile.Sums i.val (piles n x i)) :
    Pile.Sums i.val (piles n (hopBack x) i) := by
  rw [show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i,Peel.pile]
  split
  · exact (w.stored_sums i r).pop
  exact w.stored_sums i r

end Look

theorem Walk.sums {y : Cabinet F} (m : Walk R x P y)
    (h : ∀ i : Fin n, Pile.Sums i.val (piles n x i)) :
    ∀ i : Fin n, Pile.Sums i.val (piles n y i) := by
  induction m with
  | stop => exact h
  | step w _ ih => exact ih fun i => w.step_sums i (h i)

end NR53.Front
