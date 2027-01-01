import FastLDMI.Execution.Rows.Consult
import FastLDMI.Execution.Rows.Catalog

/-! # Catalog lookup and consequently selected mask update -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq K]

def query (v : Axis V) (D : Finset V) (w : FinBook v K) (b : Ticket v W K)
    (keep : Table v Bool) := do
  let z ← ref b.toNode
  let i ← ref z.hub
  let n ← ref b.col
  let y ← get w i n
  Pulse.cases y (fun _ => ref false) fun a => consult v D keep b a

theorem query_eq (v : Axis V) (D : Finset V) (w : Book V K) (b : Ticket v W K)
    (keep : Seek.Mask V) :
    query v D (limit v w) b (limit v keep) = Seek.query v D w (forget b) keep := by
  simp only [query,Seek.query,get_exact,consult_eq]
  rfl

def step (v : Axis V) (D : Finset V) (w : FinBook v K) (b : Ticket v W K)
    (keep : Table v Bool) := do
  let a ← query v D w b keep
  let i ← ref b.hub
  let n ← ref b.col
  set keep i n a

theorem step_ok (v : Axis V) (D : Finset V) (w : Book V K) (b : Ticket v W K)
    (keep : Seek.Mask V) :
    Mirrors (limit v) (Seek.step v D w (forget b) keep)
      (step v D (limit v w) b (limit v keep)) := by
  simp only [Seek.step,step,query_eq,Mirrors,bind_val,bind_time,ref_val,ref_time]
  exact ⟨(set_exact keep b.hub b.col _).1.symm,rfl⟩

end
end FastLDMI.Global.Slate.Rows

