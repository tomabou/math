import FastLDMI.Audit.Peak.Keys

/-!
# Directory scan including the dispatch on the pending address

Parcel.walk may receive a packed row, not just a direct one. A pending
matrix slot changes the descriptor before the scalar loop starts.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable {q : Room d}
    (c : Machine I X) (A : I → I → K) (u : Locker q I K) (e : X)

def choose : List (Option I) → Evaluation (Input I K)
  | [] => ⟨x,[.branch,.load]⟩
  | none::_ => ⟨x,[.branch,.load,.tag,.branch,.load]⟩
  | some i::_ =>
    ⟨.diagonal c.H A i,[.branch,.load,.tag,.branch,.load,.load,.load,.store,.store,.store]⟩

def descend (pending : List (Option I)) (l : List I) : Evaluation (Option I) :=
  let r := choose x c A pending
  let t := different r.value c u e l
  ⟨t.value,r.events ++ t.events⟩

omit [DecidableEq K] in
theorem choose_ok (pending : List (Option I)) :
    (choose x c A pending).value.row = weak c A x.row (pending.headD none) ∧
    (choose x c A pending).events.length ≤ 10 := by
  cases pending with
  | nil => exact ⟨rfl,by simp [choose]⟩
  | cons i _ => cases i <;> exact ⟨rfl,by simp [choose]⟩

theorem descend_ok (pending : List (Option I)) :
    let r := descend x c A u e pending (entries c.row c.H)
    let t := seek (Parcel.deck c u e) u.index (weak c A x.row (pending.headD none))
    r.value = t.value ∧ r.events.length + (Parcel.walkTime - 10) ≤ Parcel.walkTime+t.cost := by
  obtain ⟨v,g⟩ := choose_ok x c A pending
  have d := different_ok (choose x c A pending).value c u e
  rw [v] at d
  refine ⟨d.1,?_⟩
  have h := d.2
  have k : 10 ≤ Parcel.walkTime := by decide
  simp only [descend,List.length_append]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
