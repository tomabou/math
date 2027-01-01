import FastLDMI.Audit.Sites.KeyGale
import FastLDMI.Audit.Sites.Access
import FastLDMI.Audit.Sites.Draft

/-!
The last global descriptor is read by `without`. Use its direct stamp
comparison. The result is the pair returned by the existing two passes,
a dense bit table and the ordered list collected from exactly that table.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
noncomputable section

def bits (D : Finset V) : V → Bool := fun i => decide (i ∈ D)
theorem bit_spec (D : Finset V) (i : V) : bits D i = true ↔ i ∈ D := by simp [bits]

def directBit (e : Entries V) (i : V) : Pulse Bool :=
  Pulse.invoke ⟨decide (e.table.stamp i < e.len),steps [.read,.jump]⟩

theorem directBit_exact {e : Entries V} (a : Direct e) (i : V) :
    directBit e i = Pulse.bit e.rows.toFinset i := by
  simp [directBit,Pulse.invoke,Pulse.bit,steps,a.2 i]

def gatherBits (d : Axis V) (cells : V → Bool) :=
  Pulse.roll d.indices (fun i => do
    let b ← Pulse.read cells i
    Pulse.join b i) [] fun v l => do
      let b ← Pulse.fst v
      let i ← Pulse.snd v
      Pulse.test b (fun _ => Pulse.cons i l) (fun _ => Pulse.ref l)

theorem gatherBits_exact (d : Axis V) (s : Finset V) :
    gatherBits d (bits s) = Pulse.collect d s := rfl

def remaining (d : Axis V) (e : Entries V) (H : Finset V) := do
  let z ← Pulse.tab d fun i => do
    let a ← directBit e i
    let b ← Pulse.bit H i
    Pulse.test a (fun _ => Pulse.xor b true) (fun _ => Pulse.ref false)
  let y ← gatherBits d z
  Pulse.join z y

theorem remaining_exact {e : Entries V} (a : Direct e) (d : Axis V) (H : Finset V) :
    let w := Coast.without d e.rows.toFinset H
    (remaining d e H).val = (bits w.val.1,w.val.2) ∧ (remaining d e H).time = w.time := by
  have h (p : V → Pulse Bool) : (Pulse.tab d p).val = bits (Pulse.mask d p).val := by
    funext i
    simp [bits,Pulse.tab_val,Pulse.mask_val,Axis.mem_bits]
  constructor
  · simp only [remaining,Coast.without,Pulse.bind_val,directBit_exact a,h,gatherBits_exact]
    rfl
  simp only [remaining,Coast.without,Pulse.bind_time,directBit_exact a,h,
    gatherBits_exact]
  rfl

theorem remaining_shows {e : Entries V} (a : Direct e) (d : Axis V) (H : Finset V) :
    let w := remaining d e H
    Mask.Shows (.dense w.val.1) w.val.2.toFinset := by
  dsimp only
  rw [(remaining_exact a d H).1]
  dsimp only
  rw [without_rows,order_set]
  exact dense_shows (bit_spec _)

end
end FastLDMI.Audit.Sites
