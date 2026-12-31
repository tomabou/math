import NR53.SparseUpdateTransfer
import NR53.UncutBoardStep
import NR53.UncutObservations
import NR53.StretchNext

/-! Where no transfer takes place, the counter and epoch are constant after the first metered command, even if earlier stops had bulk work. -/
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
open Held.Online.Sweep Held.Online.Flex Held.Online.Flex.Mass
open Alarm.Pilot (fetch message)

section
variable {Q : Sweep.Tape F} {s t l r i : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}

section

namespace Slice

end Slice

end

/-! The only metered issue needed for a constant light interval is its first command. It performs exactly the required refresh and delivers the correct epoch. -/
namespace Slice

variable {B₀ : I → Sweep.Tape F} {L : I → ℕ}

end Slice

/-! Recover mathematical witnesses from the invariant of a legal run. These witnesses are not program inputs. -/
section
open Skew Skew.Hubs

def Covered (a : Track F) (j : ℕ) :=
  ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin a.wide) U)
    (R : Hubs D H) (W : H → Wedge.FamilyOut F (Fin a.wide)), Nonempty (Look R (a.states j) W)

theorem covers (u : a.Sound) (x : j < a.stops) : Covered a j := by
  classical
  have y : 0 < leftTime (a.states j) := positive_steps u.script j x
  induction j with
  | zero =>
    obtain ⟨U,H,s,D,R,W,r⟩ := u.base
    let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
    exact ⟨U,H,s,D,R,W,r.inspect y⟩
  | succ j ih =>
    obtain ⟨U,H,s,D,R,W,⟨w⟩⟩ := ih (by omega) (positive_steps u.script _ (by omega))
    rw [state_next] at y
    unfold Covered
    rw [state_next]
    exact ⟨_,_,inferInstance,_,_,_,w.next.inspect y⟩

open SparseUpdate
variable {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {W : H → Wedge.FamilyOut F (Fin a.wide)}
  {f : Mem F} {d : Alarm.Record}
variable (w : Look R (a.states j) W)
variable (u : Recorded J a) (x : j < a.stops)
  (g : Stream.Represents b (a.states j))
variable (e : Relay.Performs p c) (y : proceed a p j b = true)

end

/-! The decision and its two physical updates use only the event bill and the prices of the two actual boundary refreshes. -/

end

end Cruise

end NR53.Phys.Uncut.Timeline.Track
