import FastLDMI.Global.Finder.Virtual
import FastLDMI.Pulse.Matrix
import FastLDMI.Pulse.Index

/-! # Scalar construction of a masked contact table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]

namespace EmitWire
open Pulse
variable (tt : Axis T) (vv : Axis V) (u : Slots V) (i : V) 
    (ll : Axis (Axes T I)) (o : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)
    (a b : Axes T (Axes T I))

def level := do
  let p ← bit u.usable i
  test p (fun _ => do
    let h ← Pulse.read u.height i
    minus h 1) (fun _ => ref 0)

theorem level_val : (level u i).val = u.track.level i := by
  simp only [level,bit,bind_val,test_val,Pulse.read,minus,ref_val,decide_eq_true_eq]
  rfl

theorem level_time : (level u i).time ≤ 20 := by
  simp only [level,bit,bind_time,test_time,Pulse.read,minus,ref_time]
  split <;> decide

def useSlot := do
  let p ← bit u.usable i
  let h ← Pulse.read u.hub i
  let q ← equal vv i h
  let n ← Pulse.neg q
  Pulse.both p n

theorem useSlot_val : (useSlot vv u i).val ↔ Shelf.openAxis u i := by
  simp only [useSlot,bit,bind_val,Pulse.both_val,Pulse.neg_val,equal,Pulse.read,decide_eq_true_eq]
  rfl

theorem useSlot_time : (useSlot vv u i).time ≤ 25 := by
  simp only [useSlot,bit,bind_time,Pulse.neg,Pulse.both,test_time,ref_time,equal,Pulse.read,ite_self]
  decide

def slot := view a
    (fun i => do
      let t ← ref (inl i : Axes T I)
      let h ← Pulse.read o.hub t
      join true h)
    (fun d => view d
      (fun i => do
        let h ← Pulse.read o.hub i
        join true h)
      (fun i => do
        let y ← useSlot ll o i
        join y i))

theorem slot_ok :
    ((slot ll o a).val.1 ↔ o.awake a) ∧ (slot ll o a).val.2 = o.address a ∧
      (slot ll o a).time ≤ 40 := by
  rcases a with i | (i|i)
  · exact ⟨⟨fun _ => trivial,fun _ => rfl⟩,rfl,show 3+(1+1+(3+1+4)) ≤ 40 by decide⟩
  · exact ⟨⟨fun _ => trivial,fun _ => rfl⟩,rfl,show 3+(3+(3+1+4)) ≤ 40 by decide⟩
  refine ⟨useSlot_val ..,rfl,?_⟩
  change 3+(3+((useSlot ll o i).time+1+4)) ≤ 40
  have := useSlot_time ll o i
  omega

def probe := do
  let x ← slot ll o a
  let y ← slot ll o b
  let p ← Pulse.fst x
  let q ← Pulse.fst y
  let i ← Pulse.snd x
  let j ← Pulse.snd y
  test p (fun _ => test q (fun _ => cell B i j) (fun _ => ref 0)) (fun _ => ref 0)

theorem probe_val : (probe ll o B a b).val = o.expose B a b := by
  simp only [probe,bind_val,Pulse.fst,Pulse.snd,test_val,cell_val,ref_val,(slot_ok ll o a).1,
    (slot_ok ll o b).1,(slot_ok ll o a).2.1,(slot_ok ll o b).2.1,Slots.expose]

theorem probe_time : (probe ll o B a b).time ≤ 120 := by
  simp only [probe,bind_time,Pulse.fst,Pulse.snd,test_time,cell_time,ref_time]
  have := (slot_ok ll o a).2.2
  have := (slot_ok ll o b).2.2
  split_ifs <;> omega

end EmitWire

end
end FastLDMI.Global.Finder
