import NR53.RouteClockTheorem
import NR53.LookDepth

/-! A positive even credit means precisely that this axis is the pivot of a shortening positive branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Phys.BranchOrder
variable {x₀ : Cabinet F} {m d s : ℕ}
open Stages
open Phys.Reader.Collect
open Classical

section

include w

def shorteningPin (i : Fin n) :=
  w.guide.stage.level i = 1 ∧ w.guide.stage.pin i = i ∧ 0 < (piles n x i).1

theorem delay_of_pin (q : w.shorteningPin i) :
    Front.due (armed x) (contact x) i.val = (piles n x i).1 := by
  rw [w.limit_at,ite_eq_left ⟨q.1,q.2.1⟩,limitOf,ite_eq_right q.2.2.ne']

theorem delay_of_other (q : ¬w.shorteningPin i) :
    Front.due (armed x) (contact x) i.val = leftTime x := by
  rw [w.limit_at]
  split
  next b =>
    have h : (piles n x i).1 = 0 :=
      Nat.eq_zero_of_not_pos fun h => q ⟨b.1,b.2,h⟩
    rw [limitOf,ite_eq_left h]
  rfl

end

end NR53.Front.Look
