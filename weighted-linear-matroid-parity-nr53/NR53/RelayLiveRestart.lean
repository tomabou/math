import NR53.BundleTrackOutput

/-! A field-uniform gate. Its per-stop allowance covers any stamp representing the current physical state, including one carried across arbitrarily many successful tests. -/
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

/-! Extract precisely the live cards of each saved pocket. A reused pocket may have a different normalizing array. -/
section
variable {Q : Sweep.Tape F} {s t l r i m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}
open Front.Look
variable {g : Device F}
open Front.Look.ScanEnv
variable {v₀ : ReplayCode F} {K : ℕ}
variable {R₀ : Mem Relay.State} {routine : Routines F}
open Skew Skew.Hubs Wedge EchoCheck
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {V : Hubs D H}
  {W : H → FamilyOut F (Fin n)} {z : Cabinet F} {π : Alarm.Plan} {d d' : Alarm.Record}
variable {u₀ : TimerCode F} {A C : ℕ}
variable {P₀ : ℕ}
variable {w : Look V z W} {s₀ : Pocket F} {ρ : Fin n → ℕ} {q₀ : Reel F}
  {base₀ : Mem ℕ} {box : Mem (Pocket F)} {ds : List Alarm.Record}
  {v : Player F} {X : Type}

/-! An extensional reference for the live replay. Only the verification proof refers to its full vector of decisions. -/
def reference (a : Track F) (p : Relay.Scan F) (R : Mem Relay.State) : Feed F :=
  (viewing a R,selectedFlags a p)

def orders (v : Player F) (a : Track F) (p : Relay.Scan F) (R : Mem Relay.State) :=
  v.archiveAt (reference a p R) a.stops

/-! To reconstruct a fresh stamp one only needs the arrays in the dock, the current cards and a scalar time. The dummy matrix is never probed. -/
abbrev Refill (F : Type) := (Dock F × Pocket F) × ℤ

/-! Charge three scalar loops for rebuilding keys, marks, and velocities. No complete card vector is used as an atomic operation. -/

abbrev FillCode (F : Type) [Field F] [DecidableEq F] := Code F (Refill F) Stream.Stamp

end

end NR53.Phys.Uncut.Timeline.Track.Cruise
