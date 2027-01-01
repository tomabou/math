import FastLDMI.Tier.Batch.Core

/-!
# Summing a single modified row per component

Each column is traversed once. The fold accumulates contributions at
the old roots, so no scan of all axes is repeated for each root.
-/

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


def contribution (x : Deck V K) (F : Draft V K) (j i : V) : Pulse (V × K) := do
  let g ← ref x.group
  let h ← read g i
  let a ← read F h
  Pulse.cases a (fun _ => join h 0) fun v => do
    let r ← ref x.next
    let k ← read r h
    let H ← ref x.H
    let u ← cell H k i
    let d ← ref v.disk
    let L ← ref d.linear
    let b ← cell L i j
    let y ← fmul u b
    join h y

def merge (p : V × K) (z : V → K) : Pulse (V → K) := do
  let i ← fst p
  let k ← snd p
  let b ← read z i
  let t ← fadd k b
  Pulse.put z i t

def sumColumn (d : Axis V) (x : Deck V K) (F : Draft V K) (j : V) : Pulse (V → K) := do
  let z ← tab d (fun _ => ref (0 : K))
  roll d.indices (contribution x F j) z merge

def rows (d : Axis V) (x : Deck V K) (F : Draft V K) : Pulse (V → V → K) :=
  tab d (sumColumn d x F)

omit [DecidableEq V] in
theorem contribution_time (x : Deck V K) (F : Draft V K) (j i : V) :
    (contribution x F j i).time ≤ 64 := by
  simp only [contribution,bind_time,ref_time,ref_val,Pulse.read]
  cases F (x.group i) <;> simp [Pulse.cases,Pulse.join,fmul]

theorem merge_time (p : V × K) (z : V → K) : (merge p z).time ≤ 20 := by
  simp [merge,Pulse.fst,Pulse.snd,Pulse.read,fadd,Pulse.put]

theorem sumColumn_time (d : Axis V) (x : Deck V K) (F : Draft V K) (j : V) :
    (sumColumn d x F j).time ≤ 8 + d.len * 95 := by
  have y := tab_le d (p:= fun _ => ref (0 : K)) (n:=1) (fun _ => le_rfl)
  simp only [sumColumn,bind_time]
  exact (Nat.add_le_add (Nat.add_le_add_right y _) (roll_le _ _ _ (contribution_time x F j)
    merge_time)).trans (by change 4+d.len*5+1+(3+d.len*90) ≤ _; omega)

theorem rows_time (d : Axis V) (x : Deck V K) (F : Draft V K) :
    (rows d x F).time ≤ 4+d.len*(12+d.len*95) := by
  refine (tab_le d (sumColumn_time d x F)).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem merge_val (p : V × K) (z : V → K) (h : V) :
    (merge p z).val h = (if p.1 = h then p.2 else 0) + z h := by
  by_cases e : p.1 = h
  · subst h; simp [merge,Pulse.fst,Pulse.snd,Pulse.read,fadd,Pulse.put]
  simp [merge,Pulse.fst,Pulse.snd,Pulse.read,fadd,Pulse.put,e,Ne.symm e]

theorem contribution_val (m : F h = some v) (x : Deck V K) (j i : V) :
    (if (contribution x F j i).val.1 = h then (contribution x F j i).val.2 else 0) =
      if x.group i = h then x.H (x.next h) i * v.disk.linear i j else 0 := by
  simp only [contribution,bind_val,ref_val,Pulse.read]
  by_cases b : x.group i = h
  · rw [b,m]; rfl
  cases F (x.group i) <;> simp [Pulse.cases,Pulse.join,b]

theorem rows_val [Fintype V] (d : Axis V) (x : Deck V K)
    (m : F h = some v) (j : V) :
    (rows d x F).val j h =
      rowSum (x.part h) (x.next h) x.H (v.collect h).linear j := by
  classical
  let f : V → K := fun i =>
    if x.group i = h then x.H (x.next h) i * v.disk.linear i j else 0
  have p : (v.collect h).linear = v.disk.linear := by
    unfold Frame.collect; split <;> rfl
  have e : rowSum (x.part h) (x.next h) x.H (v.collect h).linear j = ∑ i, f i := by
    rw [rowSum,p]
    exact sum_congr rfl fun i _ => by
      by_cases b : x.group i = h <;> simp [f,Deck.part,b]
  have k : d.indices.toFinset = univ := by ext; simp [d.contains]
  rw [e,← k,List.sum_toFinset _ d.nodup]
  simp only [rows,tab_val,sumColumn,bind_val,ref_val,roll_val]
  generalize d.indices = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,merge_val,contribution_val m,ih]

end
end FastLDMI.Tier.Batch
