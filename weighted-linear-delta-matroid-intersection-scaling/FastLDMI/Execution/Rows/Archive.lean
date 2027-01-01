import FastLDMI.Execution.Rows.Keys
import FastLDMI.Execution.Rows.Load
import FastLDMI.Execution.Rows.Pass
import FastLDMI.Global.Cot.Run

/-! # The conditional install consumes and returns a finite table -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

def archive (phase : Bool) (v : Axis V) (h : V) (q : V → ℤ) (n : Fin (v.len+1))
    (r : Cells v W K) := test phase
  (fun _ => do
    let x ← Spoke.newborn K v q h
    let _ ← ref x
    let _ ← ref false
    let e ← ref (Item.mk x none)
    set r h n (some e))
  (fun _ => ref r)

theorem archive_ok (phase : Bool) (v : Axis V) (h : V) (q : V → ℤ) (n : Fin (v.len+1))
    (r : Register V W K) :
    Mirrors (limit v) (Cot.archive phase v h q n.val r) (archive phase v h q n (limit v r)) := by
  cases phase
  · exact ⟨rfl,rfl⟩
  · exact ⟨(set_exact r h n (some ⟨(Spoke.newborn K v q h).val,none⟩)).1.symm,rfl⟩

end
end FastLDMI.Global.Slate.Rows

