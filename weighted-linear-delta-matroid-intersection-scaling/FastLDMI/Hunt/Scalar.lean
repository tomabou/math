import FastLDMI.Hunt.Coins
import FastLDMI.Pulse.Left
import FastLDMI.Pulse.Index
import FastLDMI.Pulse.Block

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

/-- The input table may be a masked view. Both the value of every
entry and the cost of computing that entry have to be proved. -/
structure Reads (D : Data V K) (o : V → V → Pulse K) : Prop where
  val : ∀ i j, (o i j).val = D.B i j
  time : ∀ i j, (o i j).time ≤ 256

def sameKind (K : Type) [Field K] [DecidableEq K] (k j : Kind) :=
  Pulse.eval (K:=K) (.atom (.isKind j)) k

theorem sameKind_val (k j : Kind) : (sameKind K k j).val ↔ k = j := by
  exact decide_eq_true_iff

theorem sameKind_le (k j : Kind) : (sameKind K k j).time ≤ 2 := eval_le _ _

def mode (s : State V K) (i : V) := do
  let t ← ref s.tag
  let b ← read t i
  let k ← ref s.kind
  read k b

def rank (s : State V K) (a : Option V) := Pulse.cases a (fun _ => ref 1) (fun i => do
    let u ← ref s.stamp
    read u i)

def parent (s : State V K) (i : V) := do
  let u ← ref s.tag
  let j ← read u i
  let b ← ref s.first
  read b j

def born (s : State V K) (i : V) := do
  let a ← parent s i
  rank s a

def starts (s : State V K) (i : V) := do
  let k ← mode s i
  let b ← sameKind K k .off
  let u ← ref s.seen
  let e ← read u i
  both b e

def waits (d : Axis V) (m : V → V) (s : State V K) (i : V) := do
  let u ← ref s.stamp
  let a ← read u i
  let z ← le a 0
  let k ← mode s i
  let f ← sameKind K k .pin
  let b ← read m i
  let w ← equal d b i
  let y ← both f w
  let g ← sameKind K k .full
  let t ← ref s.tag
  let j ← read t i
  let l ← equal d j i
  let r ← neg l
  let p ← both g r
  let q ← either y p
  both z q

@[simp] theorem mode_val (s : State V K) (i : V) : (mode s i).val = s.mode i := rfl
theorem mode_time (s : State V K) (i : V) : (mode s i).time = 11 := rfl

@[simp] theorem rank_val (s : State V K) (a : Option V) : (rank s a).val = s.rank a := by
  cases a <;> rfl

theorem rank_le (s : State V K) (a : Option V) : (rank s a).time ≤ 8 := by
  cases a <;> exact Nat.le_of_ble_eq_true rfl

@[simp] theorem parent_val (s : State V K) (i : V) : (parent s i).val = s.parent i := rfl
theorem parent_time (s : State V K) (i : V) : (parent s i).time = 11 := rfl
@[simp] theorem born_val (s : State V K) (i : V) : (born s i).val = s.born i := by
  simp only [born,bind_val,parent_val,rank_val,State.born]

theorem born_le (s : State V K) (i : V) : (born s i).time ≤ 20 :=
  block (parent_time _ _).le (rank_le _)

theorem starts_val (s : State V K) (i : V) : (starts s i).val ↔ s.starts i := by
  simp only [starts,bind_val,both_val,ref_val,Pulse.read,mode_val,sameKind_val,State.starts]

theorem starts_le (s : State V K) (i : V) : (starts s i).time ≤ 32 := by
  simp only [starts,bind_time,mode_val,mode_time,Pulse.read,both,test_time,ref_time,ite_self]
  have := sameKind_le (K:=K) (s.mode i) .off; omega

theorem waits_val (d : Axis V) (D : Data V K) (s : State V K) (i : V) :
    (waits d D.hub s i).val ↔ s.waits D i := by
  simp only [waits,bind_val,both_val,ref_val,Pulse.read,le,decide_eq_true_eq,Nat.le_zero,
    either_val,neg_val,equal,mode_val,sameKind_val,State.waits,State.free,ne_eq]

theorem waits_le (d : Axis V) (m : V → V) (s : State V K) (i : V) :
    (waits d m s i).time ≤ 96 := by
  simp only [waits,bind_time,mode_val,mode_time,Pulse.read,le,equal,both,either,Pulse.neg,test_time,
    ref_time,ite_self]
  have := sameKind_le (K:=K) (s.mode i) .pin
  have := sameKind_le (K:=K) (s.mode i) .full
  omega


end
end FastLDMI.Hunt.Code
