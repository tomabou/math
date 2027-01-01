import FastLDMI.Audit.SheetLease.Balanced
import FastLDMI.Tier.Tail.Margin

/-! # The installed low-forest pricer and its output page -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Tier.Panel
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    [Field K] [DecidableEq K]
variable (G : MM.Kernels) (c : ℕ) (cfg : Solver T I K)
  (alg : Gliding.Weak.Algorithm (Axes T I) K)

def install (s : ℕ) (k : Record I) (Y : Bin (Axes T I) K)
    (u : Store (Axes T I) K) (d : Tiny.Ticket T I) := do
  let x ← paid (Pulse.ref d.changed)
  let y ← paid (Pulse.ref d.observed)
  let f ← paid (Pulse.ref d.pairing)
  let p ← paid (Pulse.ref d.old)
  let q ← paid (Pulse.ref d.next)
  let t ← revise G c alg cfg.both (cfg.both.sum cfg.both) s Y x y f p q
    (Readings.issue cfg.both cfg.fast) u
  paid (Pulse.ref (Install.Snapshot.mk k Y t))

theorem install_eq (s : ℕ) (k : Record I) (Y : Bin (Axes T I) K)
    (u : Store (Axes T I) K) (d : Tiny.Ticket T I) :
    Verified (install G c cfg alg s k Y u d)
      (Tiny.install (Readings.algorithm cfg.both cfg.fast alg (External.patch G c)) s k Y u d) := by
  unfold install Tiny.install Readings.algorithm
  apply Verified.seq (unmodified _); intro x
  apply Verified.seq (unmodified _); intro y
  apply Verified.seq (unmodified _); intro f
  apply Verified.seq (unmodified _); intro p
  apply Verified.seq (unmodified _); intro q
  apply Verified.seq (revise_eq G c alg cfg.both (cfg.both.sum cfg.both) s Y x y f p q _ u)
  intro t
  exact unmodified _

variable (α : I → ℤ) (s : ℕ) (o C : Finset I) (x : Memory T I K)

def price := do
  let v ← paid (Pulse.ref x.snap)
  let b ← paid (Pulse.ref x.marks)
  let k ← paid (Pulse.ref v.saved)
  let z ← paid (Pulse.ref k.saved)
  let Y ← paid (Pulse.ref v.bank)
  let u ← paid (Pulse.ref v.tree)
  let d ← paid (Tiny.encode cfg.both cfg.right α b o z C)
  install G c cfg alg s k Y u d

theorem price_eq :
    Verified (price G c cfg alg α s o C x)
      (Readings.pricer cfg alg (External.patch G c) α s o C x) := by
  unfold price Readings.pricer Tiny.price
  apply Verified.seq (unmodified _); intro v
  apply Verified.seq (unmodified _); intro b
  apply Verified.seq (unmodified _); intro k
  apply Verified.seq (unmodified _); intro z
  apply Verified.seq (unmodified _); intro Y
  apply Verified.seq (unmodified _); intro u
  apply Verified.seq (unmodified _); intro d
  exact install_eq G c cfg alg s k Y u d

def update := do
  let g ← price G c cfg alg α s o C x
  let a ← paid (Pulse.ref x.active)
  let p ← paid (Pulse.ref x.price)
  let m ← paid (Pulse.ref x.marks)
  let z ← paid (Pulse.ref g.saved)
  let w ← paid (Pulse.ref z.saved)
  let u ← paid (Flux.revise cfg.right m C w)
  paid (Pulse.ref (Memory.mk a p u g))

theorem update_eq :
    Verified (update G c cfg alg α s o C x)
      (Tail.update cfg (Readings.pricer cfg alg (External.patch G c)) α s o C x) := by
  unfold update Tail.update
  apply Verified.seq (price_eq G c cfg alg α s o C x); intro g
  apply Verified.seq (unmodified _); intro a
  apply Verified.seq (unmodified _); intro p
  apply Verified.seq (unmodified _); intro m
  apply Verified.seq (unmodified _); intro z
  apply Verified.seq (unmodified _); intro w
  apply Verified.seq (unmodified _); intro u
  exact unmodified _


end
end FastLDMI.Audit.SheetLease
