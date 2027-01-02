import NR53.NeedleSides
import NR53.UncutAlarmStep
import NR53.NeedleBill

/-! Only the final call of a period invokes a search. Account for the actual search independently of the tree operations in the prefix. -/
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
variable {Q : Sweep.Tape F} {s t l r i w m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}
variable {L : Finset ℕ}

/-! The range-tree part of the relay pays a logarithmic charge per command and per activated cross-axis entry, independent of the numerical window. -/

theorem border_total (v : a.Sound) :
    (∑ j ∈ Finset.range a.calls, Relay.border (dial a.start) (signals a.start j)) ≤
      1728*(a.high*a.cols) := by
  obtain ⟨U,H,u,D,R,P,y⟩ := v.base
  have f := Relay.Bypass.from_trace (v.script.traced size) v.clocks size y v.order
  have g : Relay.Bypass.borders (dial a.start) (signals a.start) a.calls ≤
      1728*(a.high*a.cols) :=
    f.trans ((Nat.mul_le_mul_left _ v.geometry.area).trans_eq (by ring))
  simp only [Relay.split_border,sum_add_distrib,← sum_mul]
  exact g

end Cruise

end NR53.Phys.Uncut.Timeline.Track
