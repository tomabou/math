import NR53.ClockShortDeadline
import NR53.AlarmMap

/-! A successful journal reading preserves the velocity cache and routing table. The old mark and the newly assigned hub agree even on nonfull parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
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

theorem follows_pin {Y : Drive F} [Fintype H] (a : OnRoot R Y) (j : Fin n) :
    (nextData Y.1.1 (rootMap Y)).2.1 j.val = markAt (rootMap Y) j.val := by
  obtain ⟨A,g,s,_,_,q⟩ := EchoCheck.named a.lit
  exact (a.pin s j).trans ((congrArg Fin.val (q j)).symm.trans (s.pin j).symm)

include w

theorem next_mark (z : EchoCheck.closed (climb x) = true) (i : Fin n) :
    (hopBack x).1.1.1.1.2.1 i.val = markAt (contact x) i.val := by
  let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  have h := w.state.root
  rw [EchoCheck.no_open (h.data.bound.trans_eq h.data.length.symm) z]
  exact follows_pin (powered w.state) i

variable {f : Reply F}
variable (h : Pulse.Reading (armed (hopBack x)) (tap (contact x) n) f)

include h

end Look

end NR53.Front
