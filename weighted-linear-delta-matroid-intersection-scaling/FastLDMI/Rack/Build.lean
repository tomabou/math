import FastLDMI.Rack.Guide
import FastLDMI.Pulse.Index
import FastLDMI.Redo.Pack

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Rack
open Pulse
noncomputable section
variable {V K U : Type} [DecidableEq V] {n k t : ℕ} {C J : Finset V} {l : List V} {i j h : V}

open Redo

section Lines
variable [Zero K] {p : V → Pulse K} {g : Guide V}

def datum (g : Guide V) (p : V → Pulse K) (i : Fin (g.len+1)) := do
  let j ← restrict g.len i.val
  Pulse.cases j (fun _ => ref 0) fun k => do
    let t ← read g.keys k
    p t

def store (g : Guide V) (p : V → Pulse K) := do
  let y ← tab (slots (g.len+1)) (datum g p)
  Line.publish g.slot y

theorem datum_key (g : Guide V) (p : V → Pulse K) (i : Fin g.len) :
    (datum g p i.castSucc).val = (p (g.keys i)).val := by
  simp only [datum,bind_val,restrict_val,Fin.val_castSucc,dif_pos i.isLt,Pulse.cases,Pulse.read]

theorem datum_zero (g : Guide V) (p : V → Pulse K) :
    (datum g p (Fin.last g.len)).val = 0 := by
  simp only [datum,bind_val,restrict_val,Fin.val_last,dif_neg (lt_irrefl _),Pulse.cases,ref_val]

theorem datum_le (g : Guide V) (a : ∀ j, (p j).time ≤ n) (i : Fin (g.len+1)) :
    (datum g p i).time ≤ n+16 := by
  simp only [datum,bind_time,restrict_time]
  cases (restrict g.len i.val).val with
  | none => simp [Pulse.cases]
  | some j =>
    have := a (g.keys j)
    simp only [Pulse.cases,bind_time,Pulse.read]; omega

theorem store_val (w : Lists g J) (p : V → Pulse K) (i : V) :
    (store g p).val i = if i ∈ J then (p i).val else 0 := by
  simp only [store,bind_val,tab_val,Line.publish_val]
  split
  · rename_i m
    obtain ⟨j,s,rfl⟩ := w.good i m
    rw [s,datum_key]
  · rename_i m; rw [w.missing _ m,datum_zero]

theorem store_le (w : Lists g J) (a : ∀ i, (p i).time ≤ n) :
    (store g p).time ≤ (J.card+1)*(n+32) := by
  simp only [store,bind_time,Line.publish_time]
  have t := tab_le (slots (g.len+1)) (datum_le g a)
  rw [slots_len] at t
  rw [← w.length]
  simp only [Nat.mul_add] at t ⊢; omega
end Lines

open Scan.Machine.Code
theorem visits_sum (l : List V) (a : V → ℕ) :
    visits a l = (l.map a).sum+4*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [visits,List.map_cons,List.sum_cons,List.length_cons,ih]; omega

theorem tab_time [Fintype V] (v : Axis V) (p : V → Pulse K) :
    (tab v p).time = 4*(v.len+1) + ∑ i, (p i).time := by
  have e : v.indices.toFinset = univ := by ext; simp [v.contains]
  simp only [Pulse.tab,visits_sum,← List.sum_toFinset _ v.nodup,e,Axis.len]; omega

theorem tab_bound [Fintype V] (v : Axis V) {p : V → Pulse K} (a : V → ℕ)
    (e : ∀ i, (p i).time ≤ a i) : (tab v p).time ≤ 4*(v.len+1) + ∑ i, a i := by
  rw [tab_time]
  exact Nat.add_le_add_left (sum_le_sum fun i _ => e i) _


end
end FastLDMI.Rack
