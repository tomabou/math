import FastLDMI.PressAudit.Evaluate

/-! Every delayed term uses the ten-event implementation of the selected source. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [Zero K]

def send (w : Axis W) (u : W → Sheet U K) (d : Heavy.Band U K) := do
  let k ← charge (Pulse.ref d.key)
  let a ← tab w (fun j => events (sample u j k))
  charge (Pulse.join d a)

theorem send_ok (w : Axis W) (u : W → Sheet U K) (d : Heavy.Band U K) :
    send w u d = charge (Delivery.send w (fun j => sheet (u j)) d) := by
  simp only [send,sample_ok]
  rfl

def shots (w : Axis W) (s : Delivery.Stage U K) (u : W → Sheet U K) := do
  let b ← charge (Pulse.ref s.bands)
  roll b (send w u) [] (fun i l => charge (Pulse.cons i l))

theorem shots_ok (w : Axis W) (s : Delivery.Stage U K) (u : W → Sheet U K) :
    shots w s u = charge (Delivery.shots w s (fun j => sheet (u j))) := by
  rw [shots,funext (send_ok w u)]
  simp only [roll_charge]
  rfl

theorem all_shots [DecidableEq W] {s : Delivery.Stage U K} {p : Pass U W K}
    (w : Axis W) (h : Local p s.core) (X : Matrix U W K) :
    shots w s (lookup (evaluate w p X) (complete w h X)) =
      charge (Delivery.shots w s (Delivery.evaluate w s X).val) := by
  rw [shots_ok,lookup_ok w h X]

end
end FastLDMI.PressAudit
