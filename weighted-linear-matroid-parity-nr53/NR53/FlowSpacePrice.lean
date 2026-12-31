import NR53.RelayLiveRestart
import NR53.LaneCurrent
import NR53.UncutLongMove
import NR53.DepthInitLemma
import NR53.UncutExtraCost

/-! A checkpoint can close at most one earlier sparse record and create one new dense record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Cruise.Streaming
open Finset Front Alarm Held.Online
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}
open Front.Pulse.Journal
variable {b : Stream.Stamp} {B : I → Stream.Stamp}
open Held.Online.Sweep Held.Online.Flex Held.Online.Flex.Mass
open Alarm.Pilot (fetch message)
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
variable {s₁ : FillCode F} {G L M : ℕ} {φ : ℕ → ℕ}
open Front.Archive (normal)
variable {o : BasePair F} {handle : Mem (Data F)}
variable {σ : ℕ} {r₁ : Mem F}
variable {U₁ H₁ : Type} [Fintype U₁] {D₁ : Family F (Fin a.wide) U₁}
  {V₁ : Hubs D₁ H₁} {W₁ : H₁ → FamilyOut F (Fin a.wide)}
variable {D₀ : I → Alarm.Record}
  {js : I → ℕ} {Y : Type}

/-! A prepaid envelope for producing all final scalars. The schedule length and simultaneous event permutations do not enter this envelope. -/

structure Ready (a : Track F) (J : Issuer F) (N : ℕ) : Prop where
  selected : Selected J a
  sparse : a.Sparse (16*a.high)
  count : a.window = a.high.sqrt
  cols : a.cols ≤ N
  mass : initialMass a ≤ 10*N
  clean : Archive.Clean a.wide (roots a)

end NR53.Phys.Uncut.Timeline.Track.Cruise.Streaming
