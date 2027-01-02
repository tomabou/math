import NR53.SparseBillSelect
import NR53.SparseVisitPurse
import NR53.BundleSequenceTheorem
import NR53.DepthInitLemma

/-! Use the actual event outputs. No uniqueness of the printing order of simultaneous alarms is assumed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Cruise
open Finset Front Alarm Held.Online
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}
open Front.Pulse.Journal
variable {b : Stream.Stamp} {B : I → Stream.Stamp}
open Held.Online.Sweep Held.Online.Flex Held.Online.Flex.Mass
open Alarm.Pilot (fetch message)
variable {Q : Sweep.Tape F} {s t l r i w m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}
open Front.Look
variable {g : Device F}
open Front.Look.ScanEnv
variable {v₀ : ReplayCode F} {K : ℕ}
variable {R₀ : Mem Relay.State} {routine : Routines F}

def reportCell (R : Mem Relay.State) (i : ℕ) := ((R (i+1)).2.1,(R (i+1)).2.2.2)
def frameTable (a : Track F) := tab (a.packet 0) (a.stops+1) a.packet

def viewing (a : Track F) (R : Mem Relay.State) : Film F :=
  ((a.wide,a.capacity),(logFactor a.wide,a.ranking),frameTable a,
    tab ((R 0).2.1,(R 0).2.2.2) a.stops (reportCell R))

def selectedFlags (a : Track F) (p : Relay.Scan F) : Mem Bool :=
  tab false a.stops (test a p)

end NR53.Phys.Uncut.Timeline.Track.Cruise
