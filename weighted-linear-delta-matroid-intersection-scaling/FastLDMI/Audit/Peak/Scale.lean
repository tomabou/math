import FastLDMI.Audit.Peak.Rows
import FastLDMI.Blocking.Pipe.Tier.LiteProbe

/-!
# Guarded scalar quotient

The zero-denominator convention in the algebraic formulas is realized by
a literal. Both traces include the zero test and the branch.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

def safe (u v : K) : Evaluation K :=
  if v = 0 then ⟨0,[.zero,.branch,.literal]⟩
  else ⟨u/v,[.zero,.branch,.divide]⟩

theorem safe_ok (u v : K) :
    (safe u v).Emits (u/v) 3 ∧ (.divide ∈ (safe u v).events ↔ v ≠ 0) := by
  by_cases h : v = 0 <;> simp [Evaluation.Emits,safe,h]

def coefficient (k : I) : Evaluation K :=
  let a := x.read k
  let b := y.read k
  let z := safe b.value a.value
  ⟨z.value,a.events ++ b.events ++ z.events⟩

theorem coefficient_ok (k : I) :
    (coefficient x y k).value = y.row k / x.row k ∧
    (coefficient x y k).events.length ≤ 19 := by
  obtain ⟨⟨u,t⟩,_⟩ := safe_ok (y.row k) (x.row k)
  have l := (x.cost k).trans x.small
  have r := (y.cost k).trans y.small
  simp only [coefficient,Input.value,List.length_append,u,t,true_and]
  omega

def quotientAt (o : Arms.Dag.Order I) (l : List I) : Evaluation K :=
  let t := last x x o l
  let hd := [.load,.load,.load,.load,.jump] ++ t.events ++ [.tag,.branch]
  match t.value with
  | none => ⟨0,hd ++ [.literal,.store,.jump]⟩
  | some k =>
    let a := coefficient x y k
    ⟨a.value,hd ++ [.load] ++ a.events ++ [.store,.jump]⟩

theorem quotientAt_ok (o : Arms.Dag.Order I) (H : Finset I) :
    Within (quotientAt x y o (entries o H)) (quotient o H x.row y.row) := by
  obtain ⟨v,c⟩ := last_ok x x o H
  simp only [Within,quotientAt,quotient,v]
  cases (lastPair o H x.row x.row).value
  · refine ⟨rfl,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 9 + _ + 3 + 16 + 1 + 3
    omega
  next k =>
    obtain ⟨u,h⟩ := coefficient_ok x y k
    refine ⟨u,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 9 + _ + 3 + 16 + 1 + 3
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
