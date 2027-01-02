import NR53.RecordWireStop
import NR53.AlarmFront

/-! Before the final stop, the single deadline scalar detects exactly whether at least one old branch opens. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}
open Pulse.Journal EchoCheck

section

include w

theorem seals (g : elapsed x < Alarm.deadline (armed x)) :
    EchoCheck.closed (climb x) = true := by
  apply (closed_iff _).mpr
  intro i l r
  let j : Fin n := ⟨i,l.trans_eq w.state.root.data.length⟩
  have o := (w.flags j).mp r
  let b := w.parts.ofAxis j
  let k := w.parts.hub b
  have h : k.val < (armed x).1.1.1.1 := k.isLt.trans_eq w.state.root.data.length.symm
  have t := ((least_iff ..).mp (le_refl (Alarm.deadline (armed x)))).2 _ h
  have e : elapsed x < Front.due (armed x) (contact x) k.val := g.trans_le t
  change w.guide.stage.level k = 1 ∧ endsAt (piles n x k) (elapsed x) at o
  rw [w.limit_at,ite_eq_left ⟨o.1,b.property⟩,limitOf,ite_eq_right o.2.1.ne'] at e
  exact e.ne o.2.2.symm

theorem prior (z : EchoCheck.closed (climb x) = true) (l : elapsed x < leftTime x) :
    elapsed x < Alarm.deadline (armed x) := by
  apply (least_iff ..).mpr
  refine ⟨l,fun i h => ?_⟩
  let j : Fin n := ⟨i,h.trans_eq w.state.root.data.length⟩
  have v : elapsed x ≤ Front.due (armed x) (contact x) i := w.safe.1 j
  exact lt_of_le_of_ne v (fun e => (closed_iff _).mp z i h ((w.flags j).mpr (w.trigger l j e)))

theorem seals_iff (l : elapsed x < leftTime x) :
    EchoCheck.closed (climb x) = true ↔ elapsed x < Alarm.deadline (armed x) :=
  ⟨fun z => w.prior z l,w.seals⟩

end

/-! A shrinking head cannot reach zero before the next deadline. The residual horizon therefore shifts by the elapsed time. -/

end Look
end

/-! The recorded velocities and one scalar subtraction update the next deadline. No array minimum is evaluated at an unchanged stop. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}
open Pulse.Journal EchoCheck
variable {f : Reply F}
variable (h : Pulse.Reading (armed (hopBack x)) (tap (contact x) n) f)

include w h

theorem preserved (i : Fin n) :
    rateAt (contact (hopBack x)) i.val = rateAt (contact x) i.val ∧
    wideAt (contact (hopBack x)) i.val = wideAt (contact x) i.val := by
  have l := i.isLt.trans_eq w.state.root.data.length.symm
  have a := h.speed i.val l
  have b := h.flag i.val l
  rw [tap,tab_in _ _ i.isLt] at a b
  exact ⟨a,b⟩

end Look
end

end NR53.Front
