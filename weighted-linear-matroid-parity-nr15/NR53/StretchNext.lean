import NR53.StretchInspect
import NR53.EntryReadTrace
import NR53.UncutAlarmStep
import NR53.ClockShortInvoice

/-! Uniform price of the clock jump and the sparse test. The sum over all stops is bounded using the actual time and correction reports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Front Alarm Held.Online
namespace Cruise
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}
open Front.Pulse.Journal
variable {b : Stream.Stamp} {B : I → Stream.Stamp}

def arguments (a : Track F) (p : Relay.Scan F) (j : ℕ) (b : Stream.Stamp) : Stream.Args F :=
  (Stream.addTime b (elapsed (hopBack^[j] a.start)),a.during j,a.report p j)

def answer (a : Track F) (p : Relay.Scan F) (j : ℕ) (b : Stream.Stamp) :=
  let r := arguments a p j b
  Stream.inspect r.1 (Held.view r.2.1) r.2.2

/-! Jump, inspect the actual event output, solve, test for continuation, and prepare the new timestamp in a single program. -/

def proceed (a : Track F) (p : Relay.Scan F) (j : ℕ) (b : Stream.Stamp) :=
  decide (elapsed (hopBack^[j] a.start) < deadline (stageAt a.start j)) &&
    (answer a p j b).1

/-! The paid decision is sound. A failed test before the last stop strictly drops the mathematical potential. -/
section
open Skew Skew.Hubs
variable {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)}
variable (w : Look R (hopBack^[j] a.start) P)
variable (v : Look w.peel.hubs (hopBack (hopBack^[j] a.start)) w.peel.parts)
variable (t : a.Sound) (e : Relay.Performs p c) (l : j < a.stops)
  (g : Stream.Represents b (hopBack^[j] a.start))

section

include w t e l g

theorem exact_closed (z : EchoCheck.closed (climb (hopBack^[j] a.start)) = true) :
    answer a p j b = Look.corrections (hopBack^[j] a.start) (a.report p j) := by
  have r := w.state.root.data
  exact g.observed (Contacts.material t l).2 (r.bound.trans_eq r.length.symm) z

include v in
theorem admitted (k : v.pulseBase = w.pulseBase)
    (r : 0 < leftTime (hopBack (hopBack^[j] a.start))) :
    proceed a p j b = true := by
  obtain ⟨z,h⟩ := w.no_decline v (t.result e l).2.2 k
  rw [Look.spent] at r
  have q := w.prior z (Nat.lt_of_sub_pos r)
  unfold proceed
  rw [exact_closed w t e l g z,h]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true q,rfl⟩

end

end

end Cruise

end NR53.Phys.Uncut.Timeline.Track
