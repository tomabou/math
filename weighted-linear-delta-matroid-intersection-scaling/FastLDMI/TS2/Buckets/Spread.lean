import FastLDMI.TS2.Compress.Weighted
import FastLDMI.Pulse.Index
import FastLDMI.TS2.Strip.Packed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Compress
noncomputable section
namespace Buckets

open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le restrict_val restrict_time)
variable {V : Type} [DecidableEq V] {n l j k : ℕ} {L M : List V}
    {w : V → ℕ} {D : Finset V} {x y : V} {d : Axis V}


abbrev Box (V : Type) (n : ℕ) := Fin n → List V

def add (w : V → ℕ) (i : V) (b : Box V n) := do
  let k ← read w i
  let j ← Pulse.restrict n k
  Pulse.cases j (fun _ => ref b) fun q => do
    let L ← read b q
    let y ← cons i L
    put b q y

theorem add_time (w : V → ℕ) (i : V) (b : Box V n) :
    (add w i b).time ≤ 30 := by
  simp only [add,bind_time,restrict_time,restrict_val,Pulse.cases]
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem add_val (w : V → ℕ) (i : V) (b : Box V n) (j : Fin n) :
    (add w i b).val j = if w i = j.val then i::b j else b j := by
  simp only [add,bind_val,Pulse.read,restrict_val]
  by_cases e : w i = j.val
  · rw [e,dif_pos j.isLt,if_pos rfl]
    change Function.update b j (i::b j) j = _
    rw [Function.update_self]
  rw [if_neg e]
  split
  · rename_i h
    change Function.update b ⟨w i,h⟩ (i::b _) j = _
    rw [Function.update_of_ne (fun u => e (congrArg Fin.val u.symm))]
  rfl

def bins (n : ℕ) (L : List V) (w : V → ℕ) := do
  let b ← tab (Strip.fin n) fun _ => ref ([] : List V)
  roll L ref b (add w)

theorem bins_time (n : ℕ) (L : List V) (w : V → ℕ) :
    (bins n L w).time ≤ 8 + n*5 + L.length*37 := by
  have h := tab_le (Strip.fin n) (p := fun _ => ref ([] : List V)) (n := 1) (fun _ => le_rfl)
  rw [Strip.fin_len] at h
  have r := roll_le L (p := ref) ((tab (Strip.fin n) fun _ => ref ([] : List V)).val)
    (add w) (n := 1) (fun _ => le_rfl) (add_time w)
  rw [bins,bind_time]
  omega

theorem bins_val (n : ℕ) (L : List V) (w : V → ℕ) (j : Fin n) :
    (bins n L w).val j = L.filter fun i => w i == j.val := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (add w i (bins n L w).val).val j = _
    simp [add_val,ih,List.filter_cons]

end Buckets

end
end FastLDMI.TS2
