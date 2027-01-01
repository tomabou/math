import FastLDMI.Audit.CellOrigin.Cover
import FastLDMI.Reframe.Launch

/-!
# Explicit private scratch for the high replay

Pulse is functional, so a destructive implementation of the sweep must
either have exclusive ownership or make a copy. Here we include the
copy, keep the incoming matrix until the final pair is constructed, and
pay for both the copy and the final tabulation with the render budget.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Isolated

open Replay
variable [Fintype V] [DecidableEq K]

/-- The explicit copy is the sole argument passed to the mutable sweep.
Neither the copy nor the sweep needs to keep aliasing the returned A. -/
def replay (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K) (Y : Stripe V K)
    (a : Fin k → Action V K) (y : List (Event V K)) (A : Matrix V V K) :
    Trace (Reframe.State V K) := do
  let b ← paid (Pulse.ref T.thin)
  privateRun v A (Thaw.restore b v y) (fun t =>
    Pulse.steps Y (Replay.Code.perform v s a t) k le_rfl)

omit [Fintype V] [DecidableEq K] in
theorem replay_exact (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (a : Fin k → Action V K) (y : List (Event V K)) (A : Matrix V V K)
    (size : 4 ≤ v.len) :
    let q := replay v T s Y a y A
    let p := Reframe.replay v T s Y a y A
    q.val = p.val ∧ q.time ≤ p.time := by
  change Fits (replay v T s Y a y A) (Reframe.replay v T s Y a y A)
  unfold replay Reframe.replay
  apply Fits.seq (lifted _)
  intro b
  exact private_fits v A size (Thaw.restore b v y)
    (fun t => Pulse.steps Y (Replay.Code.perform v s a t) k le_rfl)

open Fold Conjugate

def update (v : Axis V) (M : ℕ) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (D : Finset V) (x : List (Event V K)) (A : Matrix V V K)
    (p : Prefer.Packet V K k) : Trace (Reframe.State V K) := do
  let y ← paid (Pulse.ref p.labels)
  let a ← paid (Pulse.ref p.actions)
  let B ← paid (Conjugate.run v M T D x y A)
  replay v T s Y a y B

omit [Fintype V] in
theorem update_exact (v : Axis V) (M : ℕ) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (D : Finset V) (x : List (Event V K)) (A : Matrix V V K)
    (p : Prefer.Packet V K k) (size : 4 ≤ v.len) :
    let q := update v M T s Y D x A p
    let r := Reframe.update v M T s Y D x A p
    q.val = r.val ∧ q.time ≤ r.time := by
  change Fits (update v M T s Y D x A p) (Reframe.update v M T s Y D x A p)
  unfold update Reframe.update
  apply Fits.seq (lifted _); intro y
  apply Fits.seq (lifted _); intro a
  apply Fits.seq (lifted _); intro B
  exact replay_exact v T s Y a y B size

end Isolated

end
end FastLDMI.Audit.CellOrigin
