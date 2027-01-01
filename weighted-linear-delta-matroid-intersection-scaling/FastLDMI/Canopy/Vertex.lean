import FastLDMI.Canopy.Diagram

/-! # Vertex, edge and length arrays with a constant-time entry program -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable (z : Axis W) (g : Diagram W k)

def edge (e : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t e
  Pulse.cases o (fun _ => do
    let a ← ref d.odd
    equal z e a) (fun _ => ref true)

theorem edge_val (e : W) : (edge z g e).val ↔ e ∈ g.d.edges := by
  simp only [edge,bind_val,ref_val,Pulse.read,cases_val,equal,Slot.edges,mem_insert,Slot.mem_keys]
  cases g.d.decode e <;> simp

theorem edge_le (e : W) : (edge z g e).time ≤ 16 := by
  simp only [edge,bind_time,ref_time,Pulse.read,cases_time,equal]
  split <;> decide

def edgeSet := mask z (edge z g)

theorem edgeSet_val : (edgeSet z g).val = g.d.edges := by
  ext; simp only [edgeSet,mask_val,Axis.mem_bits,edge_val]

theorem edgeSet_le : (edgeSet z g).time ≤ 4+z.len*20 := mask_le z (edge_le z g)

def vertex (a : Finset W) (x : W) := do
  let d ← ref g.d
  let e ← ref d.even
  let u ← equal z x e
  let w ← bit a x
  either u w

def vertices (a : Finset W) := mask z (vertex z g a)

theorem vertices_val : (vertices z g g.d.edges).val = g.d.verts := by
  ext
  simp only [vertices,mask_val,Axis.mem_bits,vertex,bind_val,ref_val,equal,bit,either_val,
    decide_eq_true_eq,Slot.verts,mem_insert]

theorem vertices_le (a : Finset W) : (vertices z g a).time ≤ 4+z.len*19 := by
  apply mask_le (n:=15)
  intro i
  simp only [vertex,bind_time,ref_time,equal,bit,either,test_time,ite_self]; decide

def source (e : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t e
  Pulse.cases o (fun _ => ref d.even) (fun j => do
    let p ← ref g.parent
    read p j)

theorem source_val (e : W) : (source g e).val = g.source e := by
  simp only [source,bind_val,Pulse.read,ref_val,cases_val,Diagram.source]
  cases g.d.decode e <;> rfl

theorem source_le (e : W) : (source g e).time ≤ 16 := by
  simp only [source,bind_time,ref_time,Pulse.read,cases_time]
  split <;> decide

def target (a : Finset W) (e : W) := do
  let b ← bit a e
  test b (fun _ => ref e) fun _ => do
    let d ← ref g.d
    ref d.even

theorem target_val (e : W) : (target g g.d.edges e).val = g.target e := by
  simp only [target,bind_val,bit,test_val,ref_val,decide_eq_true_eq,Diagram.target]

theorem target_le (a : Finset W) (e : W) : (target g a e).time ≤ 9 := by
  simp only [target,bind_time,ref_time,bit,test_time]
  split <;> decide

def length (e : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t e
  Pulse.cases o (fun _ => do
    let r ← ref d.odd
    let yes ← equal z e r
    test yes (fun _ => ref 1) (fun _ => ref 0)) (fun j => do
    let l ← ref g.len
    read l j)

theorem length_val (e : W) : (length z g e).val = g.span e := by
  simp only [length,bind_val,Pulse.read,ref_val,cases_val,equal,test_val,decide_eq_true_eq,
    Diagram.span]
  cases g.d.decode e <;> rfl

theorem length_le (e : W) : (length z g e).time ≤ 20 := by
  simp only [length,bind_time,ref_time,Pulse.read,cases_time,equal,test_time,ite_self]
  split <;> decide

def position (p q : W → W) := tab (z.sum z) fun i =>
  view i (read p) (read q)

theorem position_val (p q : W → W) : (position z p q).val = Sum.elim p q := by
  funext i; cases i <;> rfl

theorem position_le (p q : W → W) : (position z p q).time ≤ 4+z.len*20 := by
  have e : (z.sum z).len = z.len+z.len := by simp [Axis.len,Axis.indices]
  refine (tab_le _ (n:=6) ?_).trans (by rw [e]; omega)
  rintro (i|i) <;> exact le_rfl

end FastLDMI.Harvest.Code
