import FastLDMI.Audit.GlobalCharges.Loops
import FastLDMI.Global.Slate.Start

/-! # Exact cost of scanning the child and parent masks

The counts and the winner are obtained from the returned lists, using
one increment per marked position and one comparison per child.
No cardinality of a finite set is used to prescribe an execution cost. -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Pulse Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400

variable {V W A B K : Type}


open Slate

theorem largest_bill (l : List V) (f : V → ℕ) (m : V → V) (h : V) :
    (largest l f m h).time = 7 + l.length*22 := by
  have u (i j : V) : (Slate.compare f i j).time = 15 := by
    simp only [Slate.compare,bind_time,Pulse.read,Pulse.le,test_time,ref_time,ite_self]
  rw [largest,bind_time,roll_flat _ _ _ _ 1 15 ref_time u]
  change 3+1+(3+_)=_
  omega

variable [DecidableEq V] (v : Axis V) (C : Finset V)

theorem collect_bill :
    (collect v C).time = 3 + v.len*23 + (collect v C).val.length*4 := by
  let f := fun i => do
    let b ← bit C i
    Pulse.join b i
  let c := fun (x : Bool × V) (l : List V) => do
    let b ← Pulse.fst x
    let i ← Pulse.snd x
    test b (fun _ => Pulse.cons i l) (fun _ => ref l)
  have a (i : V) : (f i).time = 8 := rfl
  have b (i : V) (l : List V) : (c (f i).val l).time = if i ∈ C then 13 else 9 := by
    simp only [f,c,bind_time,bind_val,bit,Pulse.fst,Pulse.snd,Pulse.join,
      test_time,ref_time,Pulse.cons,decide_eq_true_eq]
    split <;> rfl
  rw [collect_val]
  change (roll v.indices f [] c).time = 3 + v.indices.length*23 + _
  generalize v.indices = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [roll,a,b,ih,List.length_cons,List.filter_cons,decide_eq_true_eq]
    split <;> (try rw [List.length_cons]) <;> omega

theorem number_bill (l : List V) (m : V → V) :
    (number v l m).time = 8 + v.len*5 + l.length*21 := by
  rw [number,bind_time,tab_flat _ _ 1 (fun _ => rfl),
    roll_flat _ _ _ _ 3 12 (fun _ => rfl) (fun _ _ => rfl)]
  omega

theorem children_bill (m : V → V) :
    (children v C m).time = 8 + v.len*42 + (children v C m).val.length*4 := by
  let f := fun i => do
    let b ← bit C i
    let j ← Pulse.read m i
    let t ← equal v j i
    Pulse.both b t
  have e (i : V) : (f i).time = 15 := by
    simp only [f,bind_time,bit,equal,Pulse.read,Pulse.both,test_time,ref_time,ite_self]
  have a : (Pulse.mask v f).time = 4 + v.len*19 :=
    congrArg (4+·) (flat_visits 15 v.indices e)
  change (Pulse.mask v f >>= Pulse.collect v).time =
    8 + v.len*42 + (Pulse.mask v f >>= Pulse.collect v).val.length*4
  rw [bind_time,bind_val,a,collect_bill]
  omega

end
end FastLDMI.Audit.GlobalCharges
