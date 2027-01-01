import FastLDMI.Execution.Rows.Archive

/-! # The cell and both matrix orientations at a leaf -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq K] [DecidableEq W]

abbrev Pair (v : Axis V) (W K : Type) := Cells v W K × Matrix W W K × Matrix W W K

def crop (v : Axis V) (x : Cot.Physical V W K) : Pair v W K :=
  (limit v x.1,x.2)

def atLeaf (phase : Bool) (v : Axis V) (ω : Axis W) (d : Depot.Grid V W) (mate : V → V)
    (b : Key v W K) (x : Pair v W K) := do
  let a ← ref b.val.toNode
  let h ← ref a.hub
  let t ← ref a.tree
  let n ← ref (slot b)
  let q ← ref a.rates
  let r ← Pulse.fst x
  let z ← Pulse.snd x
  let y ← archive phase v h q n r
  let _ ← ref t
  let u ← Cot.turn phase ω d mate h t z
  Pulse.join y u

theorem atLeaf_eq (phase : Bool) (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (mate : V → V) (b : Key v W K) (x : Cot.Physical V W K) :
    Mirrors (crop v) (Cot.run phase v ω d mate b.val x)
      (atLeaf phase v ω d mate b (crop v x)) := by
  obtain ⟨h,t⟩ := archive_ok phase v b.val.hub b.val.rates (slot b) x.1
  refine ⟨Prod.ext h rfl,?_⟩
  rw [slot_value] at t
  simp only [Cot.run,atLeaf,bind_time,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,crop,t]

end
end FastLDMI.Global.Slate.Rows

