import NR53.HotStage
import NR53.LookRank

/-! At the end of a motion, every newly stored hot part whose support and
pivot did not change has a nontrivial shear at a price tie. -/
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

def created := univ.filter (fun i => w.guide.stage.pin i = i ∧
    w.guide.stage.level i = 2 ∧ ¬Save.Fused w.guide (w.guide.toHead i))

include v

end Look
end NR53.Front
