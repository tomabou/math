import FastLDMI.Audit.Peak.Rows

/-!
# Choosing a monomorphic row reader

The page loader tests the row kind only at entry to the loop.
The returned closure holds a constant number of references. Its
fragment for one lane contains no matrix, list, or aggregate operation.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

def kernel : Input I K → Evaluation (I → Evaluation K)
  | .direct v =>
    ⟨fun i => ⟨v i,[.load,.fetch]⟩,[.tag,.branch,.load,.store]⟩
  | .zero =>
    ⟨fun _ => ⟨0,[.literal]⟩,[.tag,.branch,.literal,.store]⟩
  | .diagonal h a j =>
    ⟨fun i => if j ∈ h ∧ i ∈ h then
        ⟨a j i,[.fetch,.branch,.fetch,.branch,.fetch,.fetch]⟩
      else ⟨0,[.fetch,.branch,.fetch,.branch,.literal]⟩,
      [.tag,.branch,.load,.load,.load,.store,.store,.store]⟩
  | .paged s r =>
    ⟨fun i => if i ∈ s.ordinary then
        ⟨(r.pages (bandOf s.width i)).data i,[.fetch,.branch,.fetch,.fetch,.fetch,.fetch]⟩
      else ⟨r.base i,[.fetch,.branch,.load,.fetch]⟩,
      [.tag,.branch,.load,.load,.store,.store]⟩

omit [DecidableEq K] in
theorem kernel_ok : (kernel x).events.length ≤ 8 ∧
    ∀ i, ((kernel x).value i).value = x.row i ∧ ((kernel x).value i).events.length ≤ 6 := by
  constructor
  · cases x <;> simp [kernel]
  intro i
  cases x <;> simp only [kernel,Input.row,block,Lite.Row.read,Pi.zero_apply] <;>
    (try split_ifs) <;> simp

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
