import NR53.LiningWalk

/-! The horizon suffices to bound the sort depth. Any valid execution has at most this many records, even with simultaneous expirations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot

include w

theorem dated_length (q : Dated x ds) : ds.length ≤ leftTime x := by
  induction ds generalizing U H D R x P with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases q with
    | cons _ _ y =>
      cases l with
      | nil => exact w.positive
      | cons b l =>
        obtain ⟨v⟩ := w.next.inspect y.pos
        have f := ih v y
        rw [spent] at f
        rw [List.length_cons]
        have := w.pos
        have := w.le
        omega

end NR53.Front.Look
