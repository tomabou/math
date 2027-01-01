import FastLDMI.Execution.Rows.Keys
import FastLDMI.Execution.Rows.Pass
import FastLDMI.Global.Lineup.Trim

/-! # Finite mask reads while retaining the suffix -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

def trim (keep : Table v Bool) (S : List (Key v W K)) :=
  roll S Pulse.ref [] fun b z => do
    let h ← ref b.val.hub
    let n ← ref (slot b)
    let k ← get keep h n
    Pulse.test k (fun _ => Pulse.ref []) (fun _ => Pulse.cons b z)

theorem trim_eq (keep : Seek.Mask V) (S : List (Key v W K)) :
    (trim (limit v keep) S).val.map Subtype.val = (Lineup.trim keep (S.map Subtype.val)).val ∧
    (trim (limit v keep) S).time = (Lineup.trim keep (S.map Subtype.val)).time := by
  induction S with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih =>
    have u := ih.1
    have t := ih.2
    simp only [trim,Lineup.trim] at u t ⊢
    simp only [List.map_cons,roll,bind_val,bind_time,ref_val,ref_time,
      Pulse.test_val,Pulse.test_time,get_exact,slot_value] at u t ⊢
    rw [t]
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨congrArg (List.cons b.val) u,rfl⟩

end
end FastLDMI.Global.Slate.Rows

