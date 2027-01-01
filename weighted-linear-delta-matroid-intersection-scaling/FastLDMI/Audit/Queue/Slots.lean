import FastLDMI.TS2.Chip.Matrix
import FastLDMI.Audit.Queue.Pairs

/-! # One signature row, with two fixed header cells

`Chip.row` uses `Fin.cases` to specify the two special positions. A physical
row evaluates those separately and loops only over the suffix. In this
form even the first position needs no check for a special index.
-/
open LDMI
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

namespace Sampling
open Scan.Machine.Code
variable {K V : Type} [Field K] [DecidableEq V] {m n a : ℕ}

/-- One extent register, two scalar cells at the front, then the tail
segment of the same array. `atSlot` only specifies its contents. -/
structure Buffer (m : ℕ) (K : Type) where
  extent : ℕ
  contents : (K × K) × (Fin m → K)

def Buffer.atSlot (b : Buffer m K) : Fin (m+2) → K :=
  Fin.cons b.contents.1.1 (Fin.cons b.contents.1.2 b.contents.2)

def indicator (d : Axis V) (x : V) (o : Bool) (i : V) : Pulse K := do
  let b ← Pulse.equal d i x
  let u ← Pulse.either o b
  Pulse.test u (fun _ => Pulse.ref 1) (fun _ => Pulse.ref 0)

/-- The destination starts at offset two. Remove the two fixed cells in
order to index the original label vector. -/
def slot (k : Fin m) := do
  let j ← Pulse.plus k.val 2
  let v ← Pulse.minus j 1
  Pulse.minus v 1

theorem slot_ok (k : Fin m) : (slot k).val = k.val ∧ (slot k).time = 15 := by
  simp only [slot,Pulse.plus,Pulse.minus,Pulse.bind_val,Pulse.bind_time]
  exact ⟨by omega,trivial⟩

def payload (e : Fin m → V) (get : Chip.Read V K) (i : V) (k : Fin m) :=
  Pulse.verified (slot k) (P:=fun j => j < m) (by rw [(slot_ok k).1];exact k.isLt)
    fun j h => do
      let u ← Pulse.read e ⟨j,h⟩
      get i u

omit [Field K] [DecidableEq V] in
theorem payload_exact (e : Fin m → V) (get : Chip.Read V K) (i : V) (k : Fin m) :
    (payload e get i k).val = (get i (e k)).val ∧
    (payload e get i k).time = 20 + (get i (e k)).time := by
  obtain ⟨h,t⟩ := slot_ok k
  have f : ∀ b, (⟨(slot k).val,b⟩ : Fin m) = k := fun _ => Fin.ext h
  simp only [payload,Pulse.verified_val,Pulse.verified_time,Pulse.bind_val,Pulse.bind_time,
    Pulse.read,t,f]
  exact ⟨trivial,by omega⟩

def prepare (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) (i : V) := do
  let w ← Pulse.plus m 2
  let b ← indicator d x o i
  let y ← Pulse.read f i
  let r ← Pulse.tab (Strip.fin m) (payload e get i)
  let z ← Pulse.join b y
  let u ← Pulse.join z r
  Pulse.ref (Buffer.mk w u)

theorem extent (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) (i : V) :
    (prepare d e get f x o i).val.extent = m+2 := rfl

theorem atSlot (d : Axis V) (e : Fin m → V) (get : Chip.Read V K)
    (f : V → K) (x : V) (o : Bool) (i : V) :
    (prepare d e get f x o i).val.atSlot =
      (Pulse.tab (Strip.fin (m+2)) (Chip.row d e get f x o i)).val := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ k => exact (payload_exact e get i k).1

end Sampling

end
end FastLDMI.Audit.Queue
