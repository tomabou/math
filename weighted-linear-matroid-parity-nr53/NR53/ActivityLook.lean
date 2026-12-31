import NR53.ActivityChange
import NR53.RectLink

/-! In the actual traversal the second partition refines even at simultaneous openings. The top partition of growing parts only coarsens. -/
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
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

include v
theorem cold_child (l : v.guide.stage.level i ≠ 2) :
    v.guide.stage.pin i = w.peel.pin i :=
  ((w.arrives.joins v.prefer).locked i
    (lt_of_le_of_ne (v.guide.stage.max _) l)).1

theorem old_of_child (i : Fin n) :
    w.guide.stage.pin (w.peel.pin i) = w.guide.stage.pin i :=
  congrArg Subtype.val (w.peel.parent i)

theorem activity : Activity.Step w.guide.stage v.guide.stage := by
  refine ⟨w.grows v,(Stage.hot_joins w.stays (w.arrives.joins v.prefer)).coarser,?_⟩
  intro i
  by_cases l : v.guide.stage.level i = 2
  · rw [show cold v.guide.stage i = i from ite_eq_left l]
  have k := mt (w.grows v i) l
  have t : w.guide.stage.level (w.peel.pin i) = w.guide.stage.level i := by
    rw [← w.guide.stage.common (w.peel.pin i),w.old_of_child v i,w.guide.stage.common]
  rw [cold_at l,w.cold_child v l,cold_at (t ▸ k : w.guide.stage.level (w.peel.pin i) ≠ 2),
    cold_at k,w.old_of_child v i]

end Look
end NR53.Front
