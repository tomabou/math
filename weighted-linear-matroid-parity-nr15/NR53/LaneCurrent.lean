import NR53.ArchivePublish
import NR53.SparseBillSelect
import NR53.SparseVisitPurse
import NR53.UncutConsole
import NR53.NeedleSides
import NR53.UncutLocalBack
import NR53.ArchiveTail

/-! Canonical checkpoint data. This recursion specifies the intermediate states that the paid code must reproduce, including both kinds of boundary. -/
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
variable {Q : Sweep.Tape F} {s t l r i w m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}
open Front.Look
variable {g : Device F}
variable {x y : Cabinet F} {Y : I → Cabinet F}
open Front.EchoCheck (tap)
variable {c₀ : ℕ}
open Archive (normal)
open Skew Skew.Hubs
variable {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {W : H → Wedge.FamilyOut F (Fin a.wide)}

abbrev BasePair (F : Type) := Cabinet F × Archive.Book F

/-! At a checkpoint either a complete hot-axis header is present, or live sparse information can expose one by closing precisely one spool. -/
def roots (a : Track F) := (thin a.start).2

end

end Cruise

end NR53.Phys.Uncut.Timeline.Track
