import FastLDMI.Audit.Peak.Scale

/-!
# Second test for a rank-two pair

Observe each coordinate of the virtual difference by reading its two
operands. Sharing the coefficient across the sweep avoids a hidden
look-up or a whole-vector temporary value.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

def residual (z : K) (i : I) : Evaluation K :=
  let a := x.read i
  let b := y.read i
  ⟨b.value - z*a.value,a.events ++ b.events ++ [.field,.field]⟩

omit [DecidableEq K] in
theorem residual_ok (z : K) (i : I) :
    (residual x y z i).value = y.row i - z*x.row i ∧
      (residual x y z i).events.length ≤ x.bound + y.bound + 2 := by
  simp only [residual,Input.value,true_and,List.length_append,List.length_cons,List.length_nil]
  exact Nat.add_le_add_right (Nat.add_le_add (x.cost i) (y.cost i)) 2

def second (k : I) : Evaluation (Option K) :=
  let a := y.read k
  if a.value = 0 then
    ⟨none,a.events ++ [.zero,.branch,.literal]⟩
  else
    let b := x.read k
    ⟨some (b.value/a.value),a.events ++ [.zero,.branch] ++ b.events ++ [.divide,.store]⟩

theorem second_ok (k : I) :
    (second x y k).value = (if y.row k = 0 then none else some (x.row k / y.row k)) ∧
    (second x y k).events.length ≤ 20 := by
  have l := (x.cost k).trans x.small
  have r := (y.cost k).trans y.small
  simp only [second,Input.value]
  split_ifs <;> simp <;> omega

def again (z : Option K) (i : I) : Evaluation Bool :=
  let b := match z with
    | none => y.read i
    | some a => residual y x a i
  ⟨decide (b.value ≠ 0),[.tag,.branch,.load] ++ b.events ++ [.zero,.compare]⟩

def testRow (k : I) := if y.row k = 0 then y.row else later y.row x.row k

theorem again_ok (k i : I) :
    (again x y (second x y k).value i).value = decide (testRow x y k i ≠ 0) ∧
    (again x y (second x y k).value i).events.length ≤ 23 := by
  have h := (y.cost i).trans y.small
  have a := x.small
  have b := y.small
  obtain ⟨j,t⟩ := residual_ok y x (x.row k / y.row k) i
  simp only [again,testRow,(second_ok x y k).1]
  split_ifs <;> simp [Input.value,j,later] <;> omega

theorem again_scan (o : Arms.Dag.Order I) (H : Finset I) (k : I) :
    Within (scan o (again x y (second x y k).value) (entries o H))
      (lastPair o H (testRow x y k) (testRow x y k)) := by
  apply scan_ok
  intro i _
  obtain ⟨a,s⟩ := again_ok x y k i
  exact ⟨by simpa only [or_self] using a,show (again x y (second x y k).value i).events.length + 2 ≤ 63 by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
