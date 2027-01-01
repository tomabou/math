import FastLDMI.Gale.Trim

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


def shade (d : Axis V) (s : Finset V) (f : V → K) : Pulse (V → K) :=
  Pulse.tab d fun i => do
    let v ← Pulse.bit s i
    Pulse.test v (fun _ => Pulse.read f i) (fun _ => Pulse.ref 0)

omit [Fintype V] in
theorem shade_val (d : Axis V) (s : Finset V) (f : V → K) (i : V) :
    (shade d s f).val i = if i ∈ s then f i else 0 := by
  simp [shade,Pulse.tab_val,Pulse.bit,Pulse.test_val,Pulse.read]

omit [Fintype V] in
theorem shade_le (d : Axis V) (s : Finset V) (f : V → K) :
    (shade d s f).time ≤ 4 + d.len*13 := by
  apply Pulse.tab_le d (n := 9)
  intro i
  simp only [Pulse.bind_time,Pulse.bit,Pulse.test_time,Pulse.read,Pulse.ref_time]
  split <;> decide

def patch (d : Axis V) (r : List V) (s : Finset V) (D : Data V K) :
    Measured (Data V K) :=
  let u := trim d r s D.B
  let v := shade d s D.c
  ⟨⟨D.hub,Matrix.of u.val,v.val⟩,u.time+v.time+
    steps [.read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write,
      .write,.write]⟩

structure SetUp (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (H : Finset V) (l r : List V) : Prop where
  calm : Calm h B s
  fan : Spoke.Fan ⟨h,B,f⟩ H
  lists : Spoke.Row H l r
  paired : ∀ i ∉ s, ∃ j, h j = h i ∧ j ≠ i
  live : Binary h ∨ ∃ p, Simple h p ∧ ∃ i, h i = p ∧ i ≠ p ∧ sees h B s f (Star.unitVec K i)

theorem patched (d : Axis V) (w : SetUp D.hub D.B s D.c H l r) :
    let z := patch d r s D
    Pad z.result.hub D.B s D.c z.result.B z.result.c ∧
    Spoke.Fan z.result H ∧ z.time ≤ 150*(d.len+1)*(r.length+1) := by
  have e := trim_val d w.lists (B := D.B) w.fan.empty s
  have a : Alt (Matrix.of (trim d r s D.B).val) := by
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · simp [e,w.calm.alt.diag]
    simp only [Matrix.of_apply,e,and_comm (a := j ∈ s) (b := i ∈ s)]
    split
    · exact w.calm.alt.skew i j
    simp
  refine ⟨⟨w.calm,a,fun i m j n => (e i j).trans (if_pos ⟨m,n⟩),
    fun i m j => (e i j).trans (if_neg (fun q => m q.1)),
    fun i m => (shade_val d s D.c i).trans (if_pos m),
    fun i m => (shade_val d s D.c i).trans (if_neg m),w.paired⟩,
    ⟨w.fan.together,fun i m j n => (e i j).trans ?_⟩,?_⟩
  · split
    · exact w.fan.empty i m j n
    rfl
  change (trim d r s D.B).time + (shade d s D.c).time + 14 ≤ _
  have := trim_le d r s D.B
  have := shade_le d s D.c
  nlinarith


end
end FastLDMI.Gale
