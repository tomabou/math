import FastLDMI.Audit.Peak.Blend
import FastLDMI.Blocking.Pipe.Tier.LiteSourceReader

/-!
# The second endpoint of a terminal pair

The scan consumes precisely the pointer returned by the blend. Arbitrary
outside storage cannot affect the selected second endpoint or the price.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

omit [Fintype I] in
theorem lastPair_agree (o : Arms.Dag.Order I)
    (a : ∀ i ∈ H, x i = y i) : lastPair o H x x = lastPair o H y y := by
  have h : H.filter (fun i => decide (x i ≠ 0 ∨ x i ≠ 0)) =
      H.filter (fun i => decide (y i ≠ 0 ∨ y i ≠ 0)) := by
    ext i
    by_cases m : i ∈ H
    · simp only [Finset.mem_filter,a i m]
    simp [m]
  simp only [lastPair,inspectAt,h]

variable (a b : Input I K) (old : I → K)

def endpoint (o : Arms.Dag.Order I) (l : List I) (i : I) : Evaluation (Reply I K) :=
  let t := blend a b old i l
  let p := last (.direct t.value) (.direct t.value) o l
  let r := match p.value with
    | none => Reply.loss ∅
    | some j => Reply.win (.base i j)
  ⟨r,[.load,.load,.load,.load,.jump] ++ t.events ++
    [.load,.load,.load,.load,.jump] ++ p.events ++
    [.tag,.branch,.load,.load,.allocate,.store,.store,.store,.jump]⟩

theorem endpoint_ok (o : Arms.Dag.Order I) (H : Finset I) (i : I) :
    Within (endpoint a b old o (entries o H) i) (sourcePair o H a.row b.row i) := by
  have h := blend_ok a b old o H i
  have c := h.2
  have g := last_ok (.direct (blend a b old i (entries o H)).value)
    (.direct (blend a b old i (entries o H)).value) o H
  have direct (z : I → K) : (Input.direct z).row = z := rfl
  simp only [direct,lastPair_agree o h.read] at g
  obtain ⟨k,t⟩ := g
  refine ⟨?_,?_⟩
  · simp only [endpoint,sourcePair,k]
    cases (lastPair o H (localBlend H a.row b.row i).value
      (localBlend H a.row b.row i).value).value <;> rfl
  simp only [endpoint,sourcePair,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 18 + _ + _ + 29
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
