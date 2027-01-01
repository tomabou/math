import FastLDMI.Execution.Relay.Array

/-! # The eleven and thirteen scalar actions in the two cell procedures -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

variable {V K : Type} (d : Desk (H V) K) (e : Gliding.Bank (H V) K)

def readOwner (i : V) : Run V (H V) :=
  let a := Sum.inl i
  let j := e.hub a
  let k := d.owner j
  let z := match k with
    | some b => b
    | none => j
  ⟨z,[.load,.formLeft i,.load,.hub a,.load,.owner j,.tag,.branch,.load]⟩

theorem owner_eq (i : V) : (readOwner d e i).value = d.tag e.hub (.inl i) := by
  simp only [readOwner,Desk.tag,leader]
  cases d.owner (e.hub (.inl i)) <;> rfl

def readGroup (i : V) : Run V V :=
  let u := readOwner d e i
  ⟨Sum.elim id id u.value,u.log ++ [.tag,.untag]⟩

theorem group_eq (i : V) :
    (readGroup d e i).value = Motion.erase (d.tag e.hub (.inl i)) := by
  simp only [readGroup,owner_eq,Motion.erase]

theorem group_clean (i : V) : (readGroup d e i).log.filterMap written = [] := rfl

theorem group_fee (i : V) : (readGroup d e i).log.length = 11 := rfl

variable [DecidableEq V] (t : Finset V)

/-- Both branches already have the former kind available. The branch
reads just the selected local value or the tag for a pin. -/
def readMode (i : V) : Run V Kind :=
  let u := readOwner d e i
  let k := d.kind u.value
  let v := decide (i ∈ t)
  ⟨if v then .pin else k,u.log ++ [.kind u.value,.marked i,.branch,.load]⟩

theorem mode_eq (i : V) :
    (readMode d e t i).value = if i ∈ t then Kind.pin else d.mode e.hub (.inl i) := by
  simp only [readMode,owner_eq,decide_eq_true_eq,Desk.mode]

theorem mode_clean (i : V) : (readMode d e t i).log.filterMap written = [] := rfl

theorem mode_fee (i : V) : (readMode d e t i).log.length = 13 := rfl

end
end FastLDMI.Gliding.Columns

