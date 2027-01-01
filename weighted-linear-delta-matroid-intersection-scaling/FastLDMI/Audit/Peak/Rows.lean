import FastLDMI.Audit.Peak.Scan

/-!
# Inputs of a sparse row scan

One dense row, one diagonal row and one packed row are the physical access
modes. A packed row reads its band and address from the tables filled by
the inventory pass. The two scalar fields are charged on every access.
The mathematical functions in the type of `direct` and `diagonal` are
stored arrays. An unevaluated scaled difference is represented separately.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

inductive Input (I K : Type) where
  | direct (x : I → K)
  | diagonal (H : Finset I) (A : I → I → K) (k : I)
  | paged (s : Domain I) (r : Lite.Row I K)
  | zero

def Input.row : Input I K → I → K
  | .direct x => x
  | .diagonal H A k => block H A k
  | .paged s r => Lite.Row.read s r
  | .zero => 0

def Input.read (i : I) : Input I K → Evaluation K
  | .direct x => ⟨x i,[.tag,.branch,.load,.fetch]⟩
  | .diagonal H A k =>
    if k ∈ H ∧ i ∈ H then
      ⟨A k i,[.tag,.branch,.fetch,.branch,.fetch,.branch,.fetch,.fetch]⟩
    else ⟨0,[.tag,.branch,.fetch,.branch,.fetch,.branch,.literal]⟩
  | .paged s r =>
    if i ∈ s.ordinary then
      ⟨(r.pages (bandOf s.width i)).data i,
        [.tag,.branch,.fetch,.branch,.fetch,.fetch,.fetch,.fetch]⟩
    else ⟨r.base i,[.tag,.branch,.fetch,.branch,.load,.fetch]⟩
  | .zero => ⟨0,[.tag,.branch,.literal]⟩

variable (x y : Input I K)

def Input.bound : Input I K → ℕ
  | .direct _ => 4
  | .zero => 3
  | _ => directRow

omit [LinearOrder I] [Fintype I] [Field K] [DecidableEq K] in
theorem Input.small : x.bound ≤ 8 := by
  cases x <;> exact Nat.le_of_ble_eq_true rfl

omit [DecidableEq K] in
theorem Input.value (i : I) : (x.read i).value = x.row i := by
  cases x <;> simp only [Input.read,row,block,Lite.Row.read,Pi.zero_apply] <;> (try split_ifs) <;> rfl

omit [DecidableEq K] in
theorem Input.cost (i : I) : (x.read i).events.length ≤ x.bound := by
  cases x <;> simp only [Input.read,Input.bound] <;>
    (try split_ifs) <;> exact Nat.le_of_ble_eq_true rfl

def either (i : I) : Evaluation Bool :=
  let a := x.read i
  if a.value = 0 then
    let b := y.read i
    ⟨decide (b.value ≠ 0),a.events ++ [.zero,.branch] ++ b.events ++ [.zero,.compare]⟩
  else ⟨true,a.events ++ [.zero,.branch,.literal]⟩

theorem either_ok (i : I) :
    (either x y i).value = decide (x.row i ≠ 0 ∨ y.row i ≠ 0) ∧
      (either x y i).events.length ≤ 20 := by
  have l := (x.cost i).trans x.small
  have r := (y.cost i).trans y.small
  simp only [either,Input.value]
  split <;> simp_all <;> omega

def last (o : Arms.Dag.Order I) (l : List I) := scan o (either x y) l

theorem last_ok (o : Arms.Dag.Order I) (H : Finset I) :
    Within (last x y o (entries o H)) (lastPair o H x.row y.row) := by
  apply scan_ok
  intro i _
  obtain ⟨u,v⟩ := either_ok x y i
  exact ⟨u,show (either x y i).events.length+2 ≤ 63 by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
