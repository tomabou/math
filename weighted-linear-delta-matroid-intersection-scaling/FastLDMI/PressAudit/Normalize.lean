import FastLDMI.PressAudit.Term
import FastLDMI.PressAudit.Seq
import FastLDMI.Global.Press.Normalize

/-! Guarded row reads in the actual normalization code. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [Field K] [DecidableEq V]

def sense (v : Axis V) (m : Heavy.Machine V K) (z : Input V K) (g : V → K) (i : V) := do
  let l ← charge (Pulse.ref m.special)
  let a ← charge (Delivery.contains v i l)
  branch a (fun _ => do
    let r ← charge (Pulse.fst z)
    charge (Pulse.read r i)) (fun _ => do
    let r ← events (openRow z)
    let b ← allTerms m r i
    let u ← charge (Pulse.read g i)
    charge (Pulse.fadd u b))

theorem sense_ok (v : Axis V) (m : Heavy.Machine V K)
    (z : Input V K) (g : V → K) (i : V) :
    sense v m z g i = charge (Press.sense v m (signal z) g i) := by
  change denotes id (sense v m z g i) = _
  simp only [sense,allTerms_ok]
  rw [Press.sense]
  apply denotes_then
  intro l
  apply denotes_then
  intro b
  cases b <;> rfl

def calculate (v : Axis V) (k : V) (m : Heavy.Machine V K)
    (l : ℤ) (g : V → K) (o : Input V K) :=
  tab v fun i => do
    let p ← charge (Pulse.ref m.price)
    let a ← charge (Pulse.read p k)
    let b ← charge (Pulse.read p i)
    let z ← sense v m o g i
    charge (Press.select a b l z)

theorem calculate_ok (v : Axis V) (k : V) (m : Heavy.Machine V K) (l : ℤ)
    (g : V → K) (o : Input V K) :
    calculate v k m l g o = charge (Press.calculate v k m l g (signal o)) := by
  simp only [calculate,sense_ok]
  rfl

variable [DecidableEq H] [DecidableEq K]

def normalize (v : Axis V) (k : V) (c : Program V H K) (m : Heavy.Machine V K)
    (l : ℤ) (g : V → K) := do
  let p ← charge (Pulse.ref c)
  let o ← direct p g
  calculate v k m l g o

theorem normalize_ok (v : Axis V) (k : V) {c : Program V H K} {m : Heavy.Machine V K}
    (h : Operates c m) (l : ℤ) (g : V → K) :
    normalize v k c m l g = charge (Press.normalize v k m l g) := by
  change denotes id (normalize v k c m l g) = _
  rw [normalize,Press.normalize]
  apply local_ref
  apply denotes_bind (direct_ok h g)
  exact calculate_ok v k m l g

end
end FastLDMI.PressAudit
