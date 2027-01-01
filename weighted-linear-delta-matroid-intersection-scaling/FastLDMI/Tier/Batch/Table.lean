import FastLDMI.Tier.Batch.Rows
import FastLDMI.Tier.Batch.Skew

/-! # A simultaneous boundary update in quadratic time -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


def atAxis {A : Type} (x : Deck V K) (F : Draft V K) (i : V)
    (fallback : A) (run : Frame V K → V → V → Pulse A) : Pulse A := do
  let g ← ref x.group
  let h ← read g i
  let p ← read F h
  Pulse.cases p (fun _ => ref fallback) fun v => do
    let u ← ref x.next
    let k ← read u h
    run v h k

omit [DecidableEq V] [Field K] in
theorem atAxis_time {A : Type} (x : Deck V K) (F : Draft V K) (i : V) (fallback : A)
    {run : Frame V K → V → V → Pulse A} {n : ℕ}
    (t : ∀ v h k, (run v h k).time ≤ n) :
    (atAxis x F i fallback run).time ≤ 24+n := by
  simp only [atAxis,bind_time,ref_val,ref_time,Pulse.read]
  cases F (x.group i) with
  | none => simp [Pulse.cases]; omega
  | some v =>
    simp only [Pulse.cases,bind_time,bind_val,ref_time,ref_val]
    have := t v (x.group i) (x.next (x.group i)); omega

omit [DecidableEq V] [Field K] in
theorem atAxis_val {A : Type} (fallback : A) (run : Frame V K → V → V → Pulse A)
    (u : x.part h i) (m : F h = some v) :
    (atAxis x F i fallback run).val = (run v h (x.next h)).val := by
  simp only [atAxis,bind_val,ref_val,Pulse.read,show x.group i = h from u,m]
  rfl

def baseAt (d : Axis V) (i : V) (v : Frame V K) (h k : V) : Pulse ℤ := do
  let c ← ref v.disk
  let q ← ref c.base
  let a ← read q i
  let b ← equal d i k
  let s ← equal d i h
  let w ← Pulse.xor b s
  test w (fun _ => intNeg a) (fun _ => ref a)

def historyAt (d : Axis V) (i : V) (v : Frame V K) (_ k : V) : Pulse Bool := do
  let c ← ref v.disk
  let t ← ref c.history
  let b ← equal d i k
  test b (fun _ => ref true) (fun _ => bit t i)

def linearAt (d : Axis V) (r : V → V → K) (i j : V) (v : Frame V K)
    (h k : V) : Pulse K := do
  let c ← ref v.disk
  let L ← ref c.linear
  let a ← cell L i j
  let z ← equal d k i
  test z (fun _ => do
    let u ← read r j
    let b ← read u h
    fadd a b) (fun _ => ref a)

def skewAt (d : Axis V) (x : Deck V K) (i j : V) (v : Frame V K)
    (h k : V) : Pulse K := do
  let H ← ref x.H
  interaction d H v h k i j

def build (d : Axis V) (x : Deck V K) (F : Draft V K) : Pulse (Shared V K) := do
  let r ← rows d x F
  let q ← tab d fun i => atAxis x F i 0 (baseAt d i)
  let b ← mask d fun i => atAxis x F i false (historyAt d i)
  let L ← fill d d fun i j => atAxis x F i 0 (linearAt d r i j)
  let H ← fill d d fun i j => atAxis x F i 0 (skewAt d x i j)
  let q' ← ref q
  let L' ← ref L
  let H' ← ref H
  let b' ← ref b
  ref ⟨q',L',H',b'⟩

section
omit [Field K]

theorem baseAt_time (d : Axis V) (i : V) (v : Frame V K) (h k : V) :
    (baseAt d i v h k).time ≤ 32 := by
  simp only [baseAt,bind_time,test_time,equal,Pulse.xor,Pulse.read,intNeg,ref_time]
  split <;> decide

theorem baseAt_val (d : Axis V) (i : V) (v : Frame V K) (h k : V) :
    (baseAt d i v h k).val = flipPrice v.disk.base (pattern k h) i := by
  simp only [baseAt,bind_val,test_val,equal,Pulse.xor,Pulse.read,intNeg,ref_val,decide_eq_true_eq,
    flipPrice,pattern,mem_symmDiff,mem_singleton]
  split_ifs <;> grind

theorem historyAt_time (d : Axis V) (i : V) (v : Frame V K) (h k : V) :
    (historyAt d i v h k).time ≤ 16 := by
  simp only [historyAt,bind_time,test_time,equal,bit,ref_time]
  split <;> decide

theorem historyAt_val (d : Axis V) (i : V) (v : Frame V K) (h k : V) :
    (historyAt d i v h k).val ↔ i = k ∨ i ∈ v.disk.history := by
  simp [historyAt,test_val,equal,bit]
end

theorem linearAt_time (d : Axis V) (r : V → V → K) (i j : V)
    (v : Frame V K) (h k : V) :
    (linearAt d r i j v h k).time ≤ 32 := by
  simp only [linearAt,bind_time,test_time,cell_time,Pulse.read,fadd,equal,ref_time]
  split <;> decide

theorem linearAt_val (d : Axis V) (r : V → V → K) (i j : V)
    (v : Frame V K) (h k : V) :
    (linearAt d r i j v h k).val = v.disk.linear i j + if k = i then r j h else 0 := by
  simp only [linearAt,bind_val,test_val,cell_val,Pulse.read,fadd,equal,ref_val,decide_eq_true_eq]
  split <;> simp

theorem build_time (d : Axis V) (x : Deck V K) (F : Draft V K) :
    (build d x F).time ≤ 1024*(d.len+1)^2 := by
  have r := rows_time d x F
  have q := tab_le d (fun i => atAxis_time x F i 0 (baseAt_time d i))
  have b := mask_le d (fun i => atAxis_time x F i false (historyAt_time d i))
  have L := fun R => fill_time d d (fun i j => atAxis_time x F i 0 (linearAt_time d R i j))
  have H := fill_time d d (p:= fun i j => atAxis x F i 0 (skewAt d x i j))
    (fun i j => atAxis_time x F i 0 (n:=482) (by
      intro v h k
      rw [skewAt,bind_time,ref_time,ref_val]
      have := interaction_time d x.H v h k i j
      omega))
  simp only [build,bind_time,ref_time]
  have := L (rows d x F).val
  nlinarith

end
end FastLDMI.Tier.Batch
