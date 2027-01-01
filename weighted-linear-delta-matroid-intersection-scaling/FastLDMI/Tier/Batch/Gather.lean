import FastLDMI.Tier.Batch.Core

/-!
# Reading the boundary once

One empty history mask and two initial matrices are shared by the
whole pass. A fresh record saves references to the stripe and its
old children. A previously held record saves only an extra row.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


def save (u : Store V K) (h : V) (q : V → ℤ) (l : ℤ) (f : V → K)
    (I O : Matrix V V K) (m : Finset V) : Pulse (Disk V K) := do
  let a ← ref u.toBed
  let t ← ref a.q
  let h' ← ref h
  let q' ← ref q
  let i ← ref I
  let o ← ref O
  let r ← ref m
  let u' ← ref u
  let l' ← ref l
  let f' ← ref f
  ref (Disk.mk h' q' l' f' u' t i o r)

def readPayload (z : Payload V K) : Pulse (Store V K) := do
  let p ← snd z
  let s ← snd p
  let a ← fst s
  let b ← snd s
  ref (Store.mk a b)

def newFrame (h : V) (q : V → ℤ) (z : Payload V K)
    (L : Bin V K) (I O : Matrix V V K) (m : Finset V) : Pulse (Frame V K) := do
  let l ← fst z
  let p ← snd z
  let f ← fst p
  let u ← readPayload z
  let d ← save u h q l f I O m
  let A ← ref L
  let n ← ref (none : Option (V → K))
  let l' ← ref l
  ref ⟨d,n,A,l'⟩

def reuse (L : Bin V K) (h : V) (z : Payload V K) : Pulse (Option (Frame V K)) := do
  let l ← fst z
  let r ← snd z
  let f ← fst r
  let k ← prior L h
  let a ← diskAt L h
  Pulse.cases a (fun _ => ref none) fun d => do
    let n ← putSome f
    let y ← ref (Frame.mk d n k l)
    putSome y

def visit (d : Axis V) (h : V) (g : V → V) (L : Bin V K) (q : V → ℤ)
    (z : Payload V K) (I O : Matrix V V K) (m : Finset V) : Pulse (Option (Frame V K)) := do
  let b ← detect d g h L
  test b (fun _ => reuse L h z) (fun _ => do
    let y ← newFrame h q z L I O m
    putSome y)

def openCell (d : Axis V) (x : Deck V K) (I O : Matrix V V K)
    (m : Finset V) (h : V) (a : Cell V K) : Pulse (Option (Frame V K)) :=
  view a (fun _ => ref none) (fun s =>
    view s (fun _ => ref none) fun z => do
      let g ← ref x.group
      let p ← ref x.bins
      let L ← read p h
      let q ← ref x.q
      visit d h g L q z I O m)

def start [DecidableEq K] (d : Axis V) (x : Deck V K) (I O : Matrix V V K)
    (m : Finset V) (h : V) : Pulse (Option (Frame V K)) := do
  let r ← ref x.roots
  let b ← bit r h
  test b (fun _ => do
    let n ← ref x.nodes
    let u ← read n h
    let a ← eval (K := K) (.atom .unpack) u
    openCell d x I O m h a) (fun _ => ref none)

def identityCell (K : Type) [Field K] (d : Axis V) (i j : V) : Pulse K := do
  let b ← equal d i j
  test b (fun _ => ref 1) (fun _ => ref 0)

theorem identityCell_val (K : Type) [Field K] (d : Axis V) (i j : V) :
    (identityCell K d i j).val = if i = j then 1 else 0 := by
  simp [identityCell,test_val,equal]

theorem identityCell_time (K : Type) [Field K] (d : Axis V) (i j : V) :
    (identityCell K d i j).time ≤ 7 := by
  simp [identityCell,test_time,equal]

def gather [DecidableEq K] (d : Axis V) (x : Deck V K) : Pulse (Draft V K) := do
  let I ← fill d d (identityCell K d)
  let O ← fill d d (fun _ _ => ref (0 : K))
  let m ← mask d (fun _ => ref false)
  tab d (start d x I O m)

omit [Field K] [DecidableEq V] in
theorem reuse_time (L : Bin V K) (h : V) (z : Payload V K) :
    (reuse L h z).time ≤ 48 := by
  simp only [reuse,bind_time,bind_val,prior,diskAt,Pulse.read,ref_time,ref_val,fst,snd]
  cases L.read h <;> simp [Pulse.cases,putSome]

omit [Field K] in
theorem visit_time (d : Axis V) (h : V) (g : V → V) (L : Bin V K) (q : V → ℤ)
    (z : Payload V K) (I O : Matrix V V K) (m : Finset V) :
    (visit d h g L q z I O m).time ≤ 69+d.len*37 := by
  rw [visit,bind_time,test_time]
  have a : (newFrame h q z L I O m).time = 52 := by
    simp only [newFrame,readPayload,save,bind_time,ref_time,Pulse.fst,Pulse.snd]
  have y := detect_time d g h L
  have r := reuse_time L h z
  simp only [bind_time,a,putSome,ref_time]
  split <;> omega

omit [Field K] in
theorem openCell_time (d : Axis V) (x : Deck V K) (I O : Matrix V V K)
    (m : Finset V) (h : V) (a : Cell V K) :
    (openCell d x I O m h a).time ≤ 92+d.len*37 := by
  rcases a with a|a|z
  · exact (show 4 ≤ 92+d.len*37 by omega)
  · exact (show 7 ≤ 92+d.len*37 by omega)
  have y := visit_time d h x.group (x.bins h) x.q z I O m
  change 3+(3+(2+(2+(4+(2+(visit d h x.group (x.bins h) x.q z I O m).time))))) ≤ _
  omega

variable [DecidableEq K]

theorem start_time (d : Axis V) (x : Deck V K) (I O : Matrix V V K)
    (m : Finset V) (h : V) :
    (start d x I O m h).time ≤ 128+d.len*37 := by
  have y := openCell_time d x I O m h (Arbor.unpack (x.nodes h))
  simp only [start,bind_time,ref_time,bit,Pulse.read,test_time]
  split
  · change 2+(4+(2+(2+(4+(10+(openCell d x I O m h (Arbor.unpack (x.nodes h))).time))))) ≤ _
    omega
  omega

theorem gather_val (d : Axis V) (x : Deck V K) :
    (gather d x).val = fun h => (start d x 1 0 ∅ h).val := by
  have i : (fill d d (identityCell K d)).val = 1 := by
    ext i j
    rw [fill_val, Matrix.of_apply, identityCell_val, Matrix.one_apply]
  have z : (fill d d (fun _ _ => ref (0 : K))).val = 0 := by
    ext i j
    rw [fill_val, Matrix.of_apply, ref_val, Matrix.zero_apply]
  have m : (mask d (fun _ => ref false)).val = ∅ := by
    ext j
    rw [mask_val,Axis.mem_bits,ref_val]
    simp
  rw [gather,bind_val,bind_val,bind_val,i,z,m,tab_val]

theorem gather_time (d : Axis V) (x : Deck V K) :
    (gather d x).time ≤ 256*(d.len+1)^2 := by
  have y := fill_time d d (p := identityCell K d) (n:=7) (by
    intro i j; simp [identityCell,equal,test_time])
  have r := fill_time d d (p := fun _ _ => ref (0 : K)) (n:=1) (fun _ _ => le_rfl)
  have t := mask_le d (p := fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have b := fun I O m => tab_le d (start_time d x I O m)
  simp only [gather,bind_time]
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right y _) (Nat.add_le_add
    (Nat.add_le_add_right r _) (Nat.add_le_add (Nat.add_le_add_right t _) (b _ _ _)))) ?_
  nlinarith

end
end FastLDMI.Tier.Batch
