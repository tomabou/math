import FastLDMI.Tier.Batch.Core

/-! # Scalar formulas for the new skew entries -/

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


def spike (d : Axis V) (h i j : V) (a b : K) : Pulse K := do
  let s ← equal d h i
  let t ← equal d h j
  let u ← test s (fun _ => ref b) (fun _ => ref 0)
  let v ← test t (fun _ => ref a) (fun _ => ref 0)
  fsub u v

def coeff (d : Axis V) (h : V) (f : V → K) (i : V) : Pulse K := do
  let b ← equal d h i
  let a ← read f i
  let e ← test b (fun _ => ref 1) (fun _ => ref 0)
  fsub a e

def deferred (d : Axis V) (v : Frame V K) (h i j : V) : Pulse K := do
  let p ← ref v.disk
  let W ← ref p.skew
  let c ← cell W i j
  let r ← ref v.row
  Pulse.cases r (fun _ => ref c) fun f => do
    let a ← coeff d h f i
    let b ← coeff d h f j
    let z ← spike d h i j a b
    fadd z c

def joined (d : Axis V) (H : Matrix V V K) (v : Frame V K)
    (h k i j : V) : Pulse K := do
  let c ← cell H i j
  let a ← cell H k i
  let b ← cell H k j
  let r ← spike d k i j a b
  let z ← fsub c r
  let w ← deferred d v h i j
  fadd z w

def interaction (d : Axis V) (H : Matrix V V K) (v : Frame V K)
    (h k i j : V) : Pulse K := do
  let c ← joined d H v h k i j
  let a ← cell H k i
  let g ← joined d H v h k k j
  let u ← fmul a g
  let r ← fsub c u
  let w ← joined d H v h k k i
  let b ← cell H k j
  let t ← fmul w b
  fadd r t

theorem spike_time (d : Axis V) (h i j : V) (a b : K) :
    (spike d h i j a b).time = 19 := by
  simp [spike,test_time,equal,fsub]

theorem spike_val (d : Axis V) (h i j : V) (f : V → K) :
    (spike d h i j (f i) (f j)).val = spoke h (-f) i j := by
  simp only [spike,bind_val,test_val,ref_val,equal,decide_eq_true_eq,fsub,spoke,
    Matrix.sub_apply,vecMulVec_apply,Star.delta,Pi.neg_apply]
  split_ifs <;> ring

theorem coeff_time (d : Axis V) (h i : V) (f : V → K) :
    (coeff d h f i).time = 15 := by
  simp [coeff,test_time,equal,Pulse.read,fsub]

theorem coeff_val (d : Axis V) (h i : V) (f : V → K) :
    (coeff d h f i).val = residualRow h f i := by
  simp only [coeff,bind_val,test_val,ref_val,equal,decide_eq_true_eq,fsub,Pulse.read,
    residualRow,Pi.sub_apply,Star.delta]

theorem deferred_val (d : Axis V) (v : Frame V K) (h i j : V) :
    (deferred d v h i j).val = (v.collect h).skew i j := by
  simp only [deferred,bind_val,cell_val,ref_val,Frame.collect]
  cases v.row with
  | none => rfl
  | some f =>
    simp only [Pulse.cases,bind_val,coeff_val,spike_val]
    rfl

theorem deferred_time (d : Axis V) (v : Frame V K) (h i j : V) :
    (deferred d v h i j).time ≤ 80 := by
  simp only [deferred,bind_time,cell_time,ref_time,ref_val]
  cases v.row <;>
    simp only [Pulse.cases,bind_time,coeff_time,spike_time,ref_time,fadd] <;> decide

theorem joined_val (d : Axis V) (H : Matrix V V K) (v : Frame V K) (h k i j : V) :
    (joined d H v h k i j).val = (clean k H + (v.collect h).skew) i j := by
  simp only [joined,bind_val,cell_val,spike_val,deferred_val]
  rfl

theorem joined_time (d : Axis V) (H : Matrix V V K) (v : Frame V K) (h k i j : V) :
    (joined d H v h k i j).time ≤ 140 := by
  simp only [joined,bind_time,cell_time,spike_time,fadd,fsub]
  have := deferred_time d v h i j
  omega

theorem interaction_val (d : Axis V) (H : Matrix V V K) (v : Frame V K) (h k i j : V) :
    (interaction d H v h k i j).val =
      adjust k (H k) (clean k H + (v.collect h).skew) i j := by
  simp only [interaction,bind_val,joined_val,cell_val]
  rfl

theorem interaction_time (d : Axis V) (H : Matrix V V K) (v : Frame V K) (h k i j : V) :
    (interaction d H v h k i j).time ≤ 480 := by
  simp only [interaction,bind_time,cell_time,fadd,fsub,fmul]
  have := joined_time d H v h k i j
  have := joined_time d H v h k k j
  have := joined_time d H v h k k i
  omega

end
end FastLDMI.Tier.Batch
