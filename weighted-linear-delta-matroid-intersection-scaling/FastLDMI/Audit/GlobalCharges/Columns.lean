import FastLDMI.Audit.GlobalCharges.Loops
import FastLDMI.Global.Feed.Action

/-! # The sparse stage uses one core invocation per column

Each entry in the ledger is the actual invocation on that column.
The ledger is an observation of tabulation, not an additional table
that must be computed or read. The recorded sum charges the core once
even when many keys and bands read the same returned signal. -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Pulse Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400

variable {V W A B K : Type}

open Matrix Delivery Finder.Heavy
open scoped Matrix

variable (w : Axis W) (s : Stage V K) (X : Matrix V W K)
  (u : W → Signal V K)


def columns : List (W × Pulse (Signal V K)) :=
  w.indices.map (fun j => (j,s.core (X.col j)))

theorem column_order : (columns w s X).map Prod.fst = w.indices := by
  rw [columns,List.map_map]
  exact List.map_id _

theorem column_heads (j : W) (p : Pulse (Signal V K)) :
    (j,p) ∈ columns w s X ↔ p = s.core (X.col j) := by
  simp [columns,w.contains,eq_comm]

theorem column_value (j : W) : (evaluate w s X).val j = (s.core (X.col j)).val := rfl

theorem column_bill :
    (evaluate w s X).time = 4 + ((columns w s X).map fun a => a.2.time+10).sum := by
  rw [evaluate,tab_bill,columns,List.map_map]
  congr 2
  refine congrArg (fun f : W → ℕ => w.indices.map f) ?_
  funext j
  simp only [Function.comp_apply,bind_time,Pulse.read,ref_time,ref_val]
  change 3+1+(1+1+(s.core (X.col j)).time)+4 = _
  omega

theorem read_bill (i : V) :
    (tab w fun j => do
      let r ← Pulse.read u j
      let z ← Pulse.fst r
      Pulse.read z i).time = 4+w.len*14 :=
  tab_flat w _ 10 (fun _ => rfl)

theorem send_bill (d : Band V K) : (send w u d).time = 11 + w.len*14 := by
  have h :
      (tab w fun j => do
        let r ← Pulse.read u j
        let z ← Pulse.snd r
        Pulse.read z d.key).time = 4+w.len*14 :=
    tab_flat w _ 10 (fun _ => rfl)
  simp only [send,bind_time,ref_time,ref_val,h,Pulse.join]
  omega

theorem shots_bill :
    (shots w s u).time = 5 + s.bands.length*(22 + w.len*14) := by
  simp only [shots,bind_time,ref_time,ref_val]
  rw [roll_flat _ _ _ _ _ 5 (send_bill w u) (fun _ _ => rfl)]
  ring

variable [DecidableEq V]

theorem write_bill (i : V) : (writeAt w u i X).time = 11 + w.len*14 := by
  simp only [writeAt,bind_time,read_bill,Pulse.put,ref_time]
  omega

theorem fill_bill :
    (fill w s u X).time = 5 + s.keys.length*(18 + w.len*14) := by
  simp only [Delivery.fill,bind_time,ref_time,ref_val]
  rw [roll_flat _ _ _ _ 1 _ ref_time (fun i Y => write_bill w Y u i)]
  ring

/-- Closed cost, derived from the iterator, both folds, and their
scalar reads and writes. No normality or complexity hypothesis. -/
theorem leaf_bill :
    (leaf w s X).time =
      21 + ((columns w s X).map fun a => a.2.time+10).sum +
      s.keys.length*(18+w.len*14) + s.bands.length*(22+w.len*14) := by
  simp only [leaf,bind_time,column_bill,fill_bill,shots_bill,Pulse.join]
  ring

end
end FastLDMI.Audit.GlobalCharges
