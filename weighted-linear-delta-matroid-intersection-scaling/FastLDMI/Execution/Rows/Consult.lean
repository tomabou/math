import FastLDMI.Execution.Rows.Compare

/-! # Preserving the answer and charge of the branch comparison -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq K]

def consult (v : Axis V) (D : Finset V) (keep : Table v Bool)
    (b : Ticket v W K) (A : Node V K) := do
  let n ← ref b.toNode
  let C ← ref n.scope
  let E ← ref A.scope
  let q ← ref A.rates
  let r ← ref n.rates
  let old ← ref A.tree
  let t ← ref n.tree
  let p ← ref b.run
  let _ ← ref old
  let _ ← ref t
  let _ ← ref p
  let a ← Seek.common v D C E q r
  let e ← testTag v D keep C p old t
  Pulse.both a e

theorem consult_eq (v : Axis V) (D : Finset V) (keep : Seek.Mask V)
    (b : Ticket v W K) (A : Node V K) :
    consult v D (limit v keep) b A = Seek.consult v D keep (forget b) A := by
  simp only [consult,Seek.consult,tag_eq]
  rfl

end
end FastLDMI.Global.Slate.Rows

