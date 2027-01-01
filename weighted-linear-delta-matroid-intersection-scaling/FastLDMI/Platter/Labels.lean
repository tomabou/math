import FastLDMI.Platter.Loop
import FastLDMI.Global.Spoke.Projection

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

def highTest (d : Plan ε V K) (g : ℕ) (m : V → V) (b : V → ℕ) (i : V) := do
  let j ← Pulse.read m i
  let q ← equal d.axis j i
  let t ← Pulse.read b i
  let p ← qualify d.ties d.N g t
  let r ← Pulse.neg p
  Pulse.both q r

def labels (d : Plan ε V K) (g : ℕ) (m : V → V) := do
  let l ← ref d.axis.indices
  let b ← Slate.number d.axis l m
  Pulse.mask d.axis (highTest d g m b)

theorem labels_ok (d : Plan ε V K) (g : ℕ) (m : V → V) :
    (labels d g m).Ensures (· = d.high g m) (16+d.axis.len*450) := by
  have s := Slate.number_time d.axis d.axis.indices m
  have b : d.axis.indices.toFinset = univ :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (d.axis.contains i)
  have a := Slate.number_val (m:=m) d.axis d.axis.nodup
  rw [b] at a
  unfold labels
  apply Ensures.mono
  · apply local_read
    apply Pulse.fixed a s
    constructor
    · ext i
      simp [Plan.high,large,mask_val,highTest,Pulse.both_val,Pulse.neg_val,qualify_val,Slate.size,
        Pulse.read,equal]
    exact mask_le d.axis (n:=420) fun i => by
      have v (p) : (Pulse.neg p).time = 3 := by simp [Pulse.neg,test_time]
      have h (p r) : (Pulse.both p r).time = 3 := by simp [Pulse.both,test_time]
      simp only [highTest,bind_time,bind_val,v,h,Pulse.read,equal]
      have := qualify_time d.ties d.N g (Slate.size univ m i)
      omega
  change 2 + (8 + d.axis.len*5 + d.axis.len*21 + 1 + _) ≤ _
  omega

def entry (v : Axis V) (m : V → V) (A : Matrix V V K) (q : V → ℤ) (i j : V) := do
  let x ← Pulse.read m i
  let y ← Pulse.read m j
  let b ← equal v x y
  let r ← Pulse.read q i
  let s ← Pulse.read q j
  let u ← intAdd r s
  let p ← intEq u 0
  test p (fun _ => test b (fun _ => ref 0) fun _ => do
    let x ← cell A i j
    fneg x) (fun _ => ref 0)

theorem entry_ok (v : Axis V) (m : V → V) (A : Matrix V V K) (q : V → ℤ) (i j : V) :
    (entry v m A q i j).Ensures (· = tight q (Badge.masked m A) i j) 42 := by
  constructor
  · simp [entry,Pulse.read,equal,intAdd,intEq,test_val,fneg,tight_apply,Badge.masked]
  simp only [entry,bind_time,Pulse.read,equal,intAdd,intEq,test_time,cell_time,fneg,ref_time]
  split_ifs <;> decide

end
end FastLDMI.Platter
