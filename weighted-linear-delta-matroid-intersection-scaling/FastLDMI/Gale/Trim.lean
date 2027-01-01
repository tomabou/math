import FastLDMI.Gale.Within
import FastLDMI.Gale.Print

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


open Pulse

def cell (s : Finset V) (B : Matrix V V K) (i j : V) : Pulse K := do
  let u ← bit s i
  let v ← bit s j
  test u (fun _ => test v (fun _ => do
    let x ← read B i
    read x j) (fun _ => ref 0)) (fun _ => ref 0)

omit [Fintype V] in
theorem cell_val (B : Matrix V V K) (s : Finset V) (i j : V) :
    (cell s B i j).val = if i ∈ s ∧ j ∈ s then B i j else 0 := by
  simp [cell,bit,test_val,Pulse.read,ite_and]

omit [Fintype V] in
theorem cell_time (B : Matrix V V K) (s : Finset V) (i j : V) :
    (cell s B i j).time ≤ 19 := by
  simp only [cell,bind_time,bit,test_time,Pulse.read,ref_time]
  split <;> first | decide | split <;> decide

/-- Store the columns in r on all rows. The remaining rectangular block
uses a row in r, overwriting that row with a full array. Entries in the
all-zero block have the default zero value at their sparse addresses. -/
def trim (d : Axis V) (r : List V) (s : Finset V) (B : Matrix V V K) :
    Pulse (V → V → K) := do
  let t ← tab d fun i => edit r 0 fun j _ => cell s B i j
  edit r t fun i _ => tab d (cell s B i)

omit [Fintype V] in
theorem trim_val (d : Axis V) (w : Spoke.Row H l r)
    (e : ∀ i ∈ H, ∀ j ∈ H, B i j = 0) (s : Finset V) (i j : V) :
    (trim d r s B).val i j = if i ∈ s ∧ j ∈ s then B i j else 0 := by
  rw [trim,bind_val,edit_val w.short]
  split
  · rw [tab_val];exact cell_val _ _ _ _
  rename_i m
  simp only [tab_val,edit_val w.short,cell_val]
  split
  · rfl
  rename_i y
  rw [w.minor] at m y
  simp [e _ (not_not.mp m) _ (not_not.mp y)]

omit [Fintype V] in
theorem trim_le (d : Axis V) (r : List V) (s : Finset V) (B : Matrix V V K) :
    (trim d r s B).time ≤ 100*(d.len+1)*(r.length+1) := by
  rw [trim,bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right
    (tab_le d fun i => edit_le (fun j _ => cell_time B s i j) r 0) _)
    (edit_le (fun i _ => tab_le d (cell_time B s i)) r _)).trans ?_
  nlinarith


end
end FastLDMI.Gale
