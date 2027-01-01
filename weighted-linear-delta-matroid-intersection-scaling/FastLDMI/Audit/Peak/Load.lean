import FastLDMI.Audit.Peak.Copy

/-!
# In-place semantics of Page.load for installed row kinds

The price uses only the existing Page.load allowance. A page can be
copied to fresh storage in arbitrary initial state. Pad cells outside
the address list are abstract zeros in the specification.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable (old : I → K)

def materialize (l : List I) : Evaluation (Page I K) :=
  let s := kernel x
  let r := copy s.value old l
  ⟨r.value,s.events ++ [.load,.load,.load,.allocate,.jump] ++ r.events ++
    [.store,.store,.jump]⟩

def PageExact (H : Finset I) (p : Evaluation (Page I K)) (z : MM.Result (Page I K)) :=
  (∀ i, p.value.data i = if i ∈ H then z.value.data i else old i) ∧
  p.value.lit = z.value.lit ∧ p.events.length ≤ z.cost

theorem materialize_ok (l : List I) :
    PageExact old l.toFinset (materialize x old l) (Page.load l x.row) := by
  obtain ⟨b,v⟩ := kernel_ok x
  have c := copy_le (kernel x).value old l (fun i => (v i).2)
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [materialize,copied,List.mem_toFinset,Page.load,(v i).1 ]
    split <;> rfl
  · simp only [materialize,supported,Page.load,light,fun i => (v i).1]
  · simp only [materialize,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 5 + (5+1+3+l.length*7) + 5 + 1 + l.length*7
    omega

theorem sensor_copy (o : Arms.Dag.Order I) (H : Finset I) :
    PageExact old H (materialize x old (entries o H)) (Page.load (entries o H) x.row) := by
  simpa only [entries_set] using materialize_ok x old (entries o H)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
