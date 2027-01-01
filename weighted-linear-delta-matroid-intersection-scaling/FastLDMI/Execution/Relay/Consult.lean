import FastLDMI.Window.Relay.Choose

/-! # Two paid matrix probes or one read of an existing column -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

/-- A slot name attached to a load or store records the location
accessed by the operation. The stored values are the ones in the
desk, bank, or previous returns, never an a priori answer. -/
inductive FieldStep (W : Type) where
  | load | save | tag | branch | call | ret
  | owner (i : W)
  | hub (i : W)
  | memo (i : W)
  | side (i : W)
  | coeff (i : W)
  | column (i : W)
  | zeroTest | zero | div | mul | sub

variable {W K : Type}

def sourceSteps (j : W) : List (FieldStep W) :=
  [.load,.side j,.tag,.branch,.load]

def cellSteps : List (FieldStep W) :=
  [.load,.load,.load,.call,.save]

def correctionSteps (j : W) : List (FieldStep W) :=
  [.load,.coeff j,.load,.mul,.load,.sub,.ret]

variable [Field K] (d : Desk W K) (e : Gliding.Bank W K)

/-- Each `cell` has its own metered body. In the second branch the
second such call uses the index found through the desk's side table. -/
def consult (i : W) : Option W → Result K
  | none =>
    ⟨e.c i,([.tag,.branch,.load,.column i,.save,.ret] : List (FieldStep W)).length⟩
  | some j =>
    let s := (d.side j).getD j
    let a := e.cell i j
    let b := e.cell i s
    let ops : List (FieldStep W) :=
      [.tag,.branch,.load] ++ sourceSteps j ++ cellSteps ++ cellSteps ++ correctionSteps j
    ⟨a.value - d.coeff j * b.value,a.cost+b.cost+ops.length⟩

theorem consult_eq (i : W) (o : Option W) :
    consult d e i o = d.consult e i o := by
  cases o <;> rfl

end
end FastLDMI.Gliding.Columns

