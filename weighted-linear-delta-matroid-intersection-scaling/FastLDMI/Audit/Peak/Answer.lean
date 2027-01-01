import FastLDMI.Audit.Peak.Source

/-! # Terminal decision, including the order of the two rows -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable (old : I → K)

def answer (o : Arms.Dag.Order I) (l : List I) : Evaluation (Reply I K) :=
  let v := last x y o l
  let hd := [.load,.load,.load,.load,.jump] ++ v.events ++ [.tag,.branch]
  match v.value with
  | none => ⟨.loss ∅,hd ++ [.literal,.store,.jump]⟩
  | some i =>
    let a := x.read i
    let r := if a.value = 0 then endpoint y x old o l i else endpoint x y old o l i
    ⟨r.value,hd ++ [.load] ++ a.events ++
      [.zero,.branch,.load,.load,.load,.load,.load,.jump] ++ r.events ++ [.store,.jump]⟩

theorem answer_ok (o : Arms.Dag.Order I) (H : Finset I) :
    Within (answer x y old o (entries o H)) (sourceReply o H x.row y.row) := by
  obtain ⟨v,t⟩ := last_ok x y o H
  simp only [Within,answer,sourceReply,v]
  cases (lastPair o H x.row y.row).value with
  | none =>
    refine ⟨rfl,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 9 + _ + 13
    omega
  | some i =>
    obtain ⟨p,a⟩ := endpoint_ok x y old o H i
    obtain ⟨q,b⟩ := endpoint_ok y x old o H i
    have e := (x.cost i).trans x.small
    simp only [Input.value,List.length_append,List.length_cons,List.length_nil]
    split_ifs
    · refine ⟨q,?_⟩
      change _ ≤ 9 + _ + 8 + 11 + _ + 21
      omega
    · refine ⟨p,?_⟩
      change _ ≤ 9 + _ + 8 + 11 + _ + 21
      omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
