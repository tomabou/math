import FastLDMI.Audit.SheetLease.Pricing
import FastLDMI.Tier.Lower.Consume

/-! # The two calls to the pricer from the installed controller -/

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
variable (α : I → ℤ)

def finishAt (z : Tail.Progress T I K × ℕ × ℕ) := do
  let x ← paid (Pulse.fst z)
  let i ← paid (Pulse.snd z)
  let s ← paid (Pulse.fst i)
  let u ← paid (Pulse.ref x.now)
  let C ← paid (Tail.prior cfg.right x)
  let old ← paid (Pulse.ref x.first)
  update G c cfg alg α s old C u

theorem finishAt_eq (z : Tail.Progress T I K × ℕ × ℕ) :
    Verified (finishAt G c cfg alg α z)
      (Tail.finishAt cfg (Readings.pricer cfg alg (External.patch G c)) α z) := by
  unfold finishAt Tail.finishAt
  apply Verified.seq (unmodified _); intro x
  apply Verified.seq (unmodified _); intro i
  apply Verified.seq (unmodified _); intro s
  apply Verified.seq (unmodified _); intro u
  apply Verified.seq (unmodified _); intro C
  apply Verified.seq (unmodified _); intro old
  exact update_eq G c cfg alg α s old C u

def charge (x y : Memory T I K) := do
  let C ← paid (Tail.pickMask cfg.right x y)
  let s ← paid (Pulse.ref x.snap)
  let a ← paid (Pulse.ref s.saved)
  let o ← paid (Pulse.ref a.saved)
  update G c cfg alg α 0 o C y

theorem charge_eq (x y : Memory T I K) :
    Verified (charge G c cfg alg α x y)
      (Tail.charge cfg (Readings.pricer cfg alg (External.patch G c)) α x y) := by
  unfold charge Tail.charge
  apply Verified.seq (unmodified _); intro C
  apply Verified.seq (unmodified _); intro s
  apply Verified.seq (unmodified _); intro a
  apply Verified.seq (unmodified _); intro o
  exact update_eq G c cfg alg α 0 o C y

def tagged (x : Memory T I K) := do
  let b ← paid (cfg.ask x)
  choose b (fun _ => do
    let y ← paid (Tail.openAt cfg α true 0 x)
    charge G c cfg alg α x y)
    (fun _ => paid (Pulse.ref x))

theorem tagged_eq (x : Memory T I K) :
    Verified (tagged G c cfg alg α x)
      (Tail.consume cfg (Readings.pricer cfg alg (External.patch G c)) α x) := by
  unfold tagged Tail.consume Tail.take
  apply Verified.seq (unmodified _); intro b
  apply routed
  · apply Verified.seq (unmodified _); intro y
    exact charge_eq G c cfg alg α x y
  · exact unmodified _

def consume (b : Bool) (x : Memory T I K) :=
  choose b (fun _ => tagged G c cfg alg α x)
    (fun _ => paid ((DTree.Admission.clean cfg).single α x))

theorem consume_eq (b : Bool) (x : Memory T I K) :
    Verified (consume G c cfg alg α b x)
      (Lower.consume cfg (Readings.pricer cfg alg (External.patch G c)) α b x) := by
  unfold consume Lower.consume
  exact routed b (tagged_eq G c cfg alg α x) (unmodified _)


end
end FastLDMI.Audit.SheetLease
