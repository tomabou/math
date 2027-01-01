import FastLDMI.Audit.SheetLease.Sweep
import FastLDMI.Tier.Readings.Price

/-! # Observation through the old-history supplier and balanced edit -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
variable (G : MM.Kernels) (c : ℕ) (alg : Gliding.Weak.Algorithm V K)
    (v : Axis V) (u : Axis (V ⊕ V)) (s : ℕ) (Y : Bin V K)
    (D J : Finset V) (σ : V → V) (p q : V → ℤ)

def reissue (z : Balance.Product V K) := do
  let x ← paid (Pulse.ref z.low)
  let X ← paid (Pulse.ref z.full)
  let F ← paid (Pulse.ref z.reads)
  let T ← paid (Pulse.ref z.history)
  let g ← paid (Pulse.ref x.m)
  let owner ← paid (Pulse.ref Y.owner)
  let B ← paid (Balance.duplicate v F)
  let w ← sweep G c v u x D J σ p q X B
  paid (Balance.restore alg v σ owner g T F s w)

theorem reissue_eq (z : Balance.Product V K) :
    Verified (reissue G c alg v u s Y D J σ p q z)
      (Balance.run alg (External.patch G c) v u s Y D J σ p q z) := by
  unfold reissue Balance.run
  apply Verified.seq (unmodified _); intro x
  apply Verified.seq (unmodified _); intro X
  apply Verified.seq (unmodified _); intro F
  apply Verified.seq (unmodified _); intro T
  apply Verified.seq (unmodified _); intro g
  apply Verified.seq (unmodified _); intro owner
  apply Verified.seq (unmodified _); intro B
  apply Verified.seq (sweep_eq G c v u x D J σ p q X B); intro w
  exact unmodified _

def revise (shop : Balance.Issue V K) (x : Store V K) := do
  let z ← paid (shop s Y x σ)
  reissue G c alg v u s Y D J σ p q z

theorem revise_eq (shop : Balance.Issue V K) (x : Store V K) :
    Verified (revise G c alg v u s Y D J σ p q shop x)
      (Balance.edit alg (External.patch G c) v u shop s Y x D J σ p q) := by
  unfold revise Balance.edit
  apply Verified.seq (unmodified _); intro z
  exact reissue_eq G c alg v u s Y D J σ p q z


end
end FastLDMI.Audit.SheetLease
