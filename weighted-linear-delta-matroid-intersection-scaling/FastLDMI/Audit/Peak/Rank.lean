import FastLDMI.Audit.Peak.Stream

/-! # The complete two-scan decision
If the first scan has no candidate, execution finishes before any
second coefficient is computed. Its possible pivot address on success
is a member of the inventoried slab. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

def rank (o : Arms.Dag.Order I) (l : List I) : Evaluation (Option I) :=
  let t := last x y o l
  let hd := [.load,.load,.load,.load,.jump] ++ t.events ++ [.tag,.branch]
  match t.value with
  | none => ⟨none,hd ++ [.literal,.store,.jump]⟩
  | some k =>
    let c := second x y k
    let u := scan o (again x y c.value) l
    ⟨if u.value.isSome then some k else none,hd ++ [.load,.jump] ++ c.events ++
      [.load,.load,.load,.load,.jump] ++ u.events ++ [.tag,.branch,.load,.store,.jump]⟩

theorem rank_ok (o : Arms.Dag.Order I) (H : Finset I) :
    Within (rank x y o (entries o H)) (rankProbe o H x.row y.row) := by
  obtain ⟨v,c⟩ := last_ok x y o H
  simp only [Within,rank,rankProbe,v]
  cases (lastPair o H x.row y.row).value with
  | none =>
    refine ⟨rfl,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 9 + _ + 1 + 3
    omega
  | some k =>
    obtain ⟨u,b⟩ := again_scan x y o H k
    have s := (second_ok x y k).2
    refine ⟨by dsimp only; rw [u]; try rfl,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 9 + _ + 3 + 16 + 1 + 1 + 9 +
      (lastPair o H (testRow x y k) (testRow x y k)).cost + 1 + 5
    omega

theorem rank_here (m : (rank x y o (entries o H)).value = some k) : k ∈ H := by
  apply probe_here (o:=o) (x:=x.row) (y:=y.row)
  rw [←rankProbe_ok, ←(rank_ok x y o H).1, m]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
