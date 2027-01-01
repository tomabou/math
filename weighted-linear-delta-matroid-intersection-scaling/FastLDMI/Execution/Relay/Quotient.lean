import FastLDMI.Execution.Relay.Consult

/-! # Single zero test and guarded division for measuring a direction -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

open LDMI

variable {W K : Type}

def locate (i j a : W) : List (FieldStep W) :=
  [.load,.hub i,.load,.owner j,.tag,.branch,.load,.save,
    .load,.memo a,.tag,.branch,.load]

def consultSteps : List (FieldStep W) :=
  [.load,.load,.load,.load,.call,.save]

/-- Division uses only a nonzero divisor. The zero branch loads
one scalar constant. Both branches include a return. -/
def divide [Field K] (z : K → Bool) (x y : K) : Result K :=
  let tests : List (FieldStep Unit) := [.load,.load,.zeroTest,.branch]
  if z y then ⟨0,(tests ++ ([.zero,.ret] : List (FieldStep Unit))).length⟩
  else ⟨x/y,(tests ++ ([.div,.ret] : List (FieldStep Unit))).length⟩

variable [Field K] {z : K → Bool}

theorem guarded (h : ∀ a, z a = true ↔ a = 0) (y : K) (a : z y = false) : y ≠ 0 :=
  fun w => Bool.false_ne_true (a.symm.trans ((h _).mpr w))

theorem divide_eq (h : ∀ a, z a = true ↔ a = 0) (x y : K) :
    divide z x y = ⟨x/y,6⟩ := by
  unfold divide
  split
  · rename_i w
    rw [(h _).mp w,div_zero]
    rfl
  rfl

variable (d : Desk W K) (e : Gliding.Bank W K)

def measure (z : K → Bool) (i : W) : Result K :=
  let j := e.hub i
  let a := (d.owner j).getD j
  let b := (d.memo a).getD none
  let u := consult d e i b
  let v := consult d e a b
  let q := divide z u.value v.value
  let ops := locate i j a ++ consultSteps ++ consultSteps
  ⟨q.value,u.cost + v.cost + (ops.length+q.cost)⟩

theorem measure_eq (h : ∀ a, z a = true ↔ a = 0) (i : W) :
    measure d e z i = d.measure e i := by
  simp only [measure,consult_eq,divide_eq h]
  rfl

end
end FastLDMI.Gliding.Columns

