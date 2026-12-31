import NR53.ProjectLook
import NR53.RectPin

/-! The color and endpoint price of a sparse direction are inherited from its main coordinate. The statement also applies to the final normalized directions at the next step. -/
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
include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

def Placed (i : Fin n) (z : Fin n → F) :=
  MonoRow w.dye (w.dye i) z ∧ MonoRow w.price (w.price i) z

theorem unit_placed (i : Fin n) : w.Placed i (Skew.axis F i) := by
  constructor <;> intro k e <;> by_cases h : k = i
  all_goals first | rw [h] | exact (e (by simp [Skew.axis,h])).elim

include v in
theorem next_placed (i : Fin n) : w.Placed i (v.guide.vec i) := by
  obtain ⟨c,t⟩ := w.next.root.lit.mono
  refine ⟨v.guide.parallel w.next.root.lit.color Bool.not_not t i,?_⟩
  rw [← w.priced]
  exact w.next.root.scene.uniform v.guide i

theorem Placed.touch (l : w.Placed i z) (m : w.Placed j y) (e : z ⬝ᵥ w.current *ᵥ y ≠ 0) :
    w.dye i = !w.dye j ∧ w.price i + w.price j = 0 := by
  constructor
  · exact l.1.cross (m.1.through (D:=trimmed w.peel.family (hopBack x).1.1.1.2)
      w.next.root.lit.color Bool.not_not) e
  · have r : Graded w.current w.price Neg.neg := by
      rw [← w.priced];exact w.next.root.scene.grade
    exact eq_neg_iff_add_eq_zero.mp (l.2.cross
      (m.2.through (D:=trimmed w.peel.family (hopBack x).1.1.1.2) r neg_neg) e)

theorem Placed.source (l : w.Placed i z)
    (e : eqRow w.peel.family (hopBack x).1.1 ⬝ᵥ z ≠ 0) :
    x.1.1.2.1 - (elapsed x:ℤ) + w.price i = 0 := by
  have m : MonoRow w.price (-(x.1.1.2.1 - (elapsed x:ℤ)))
      (eqRow w.peel.family (hopBack x).1.1) := by
    rw [← w.priced]; exact w.next.root.scene.mono
  have r := m.cross l.2 e
  omega

end Look
end NR53.Front
