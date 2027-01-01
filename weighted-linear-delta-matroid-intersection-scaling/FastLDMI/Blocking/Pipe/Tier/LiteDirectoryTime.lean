import FastLDMI.Blocking.Pipe.Tier.LiteDirectoryRead

/-! Resetting the overlay is linear and preserves every name. Between resets, direct lookup has bounded size and proxy searches have a quadratic bound in the number of edits. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

namespace Directory
variable {r : Directory X}

def reset (d : Arms.Dag.Order X) (r : Directory X) : Result (Directory X) :=
  let j := start d r.key r.listed
  let scan := d.axis.len*(test1+fetch1+3*fetch1+test1+store1+pass1)
  ⟨j.value,fields 8+scan+callWith 3+j.cost+produce 1⟩

theorem reset_ok [Fintype X] (h : Sorted d) (r : Directory X) :
    (reset d r).value.Sound ∧
    (reset d r).value.key = r.key ∧ (reset d r).value.listed = r.listed ∧
    (reset d r).value.age = 0 :=
  ⟨sound_start h _ _,key_start ..,rfl,rfl⟩

@[simp] theorem age_merge (r : Directory X) (a b : X) :
    (r.merge a b).value.age = r.age+1 := by simp [merge,age,Nat.add_assoc]

@[simp] theorem age_admit (r : Directory X) (a : X) (z : Bool) :
    (r.admit a z).value.age = r.age+1 := by
  simp only [age,admit,List.length_cons];omega

theorem start_cost (d : Arms.Dag.Order X) (f : X → X) (Z : Finset X) :
    (start d f Z).cost ≤ 100*(d.axis.len+1) := by
  have u := build_cost d f Z
  simp only [start]
  scalar_charges

theorem reset_cost (d : Arms.Dag.Order X) (r : Directory X) :
    (reset d r).cost ≤ 200*(d.axis.len+1) := by
  have u := start_cost d r.key r.listed
  simp only [reset]
  scalar_charges

theorem admit_cost (r : Directory X) (a : X) (z : Bool) :
    (r.admit a z).cost ≤ 64 := by simp only [admit];scalar_charges

theorem merge_cost (r : Directory X) (a b : X) :
    (r.merge a b).cost ≤ 200*(r.age+1) := by
  have u := replace_bound (r.classes.length+1)
  have v := replace_bound r.points.length
  simp only [merge,List.length_cons,age]
  scalar_charges

theorem query_cost (r : Directory X) (a : X) :
    (r.query a).cost ≤ 160*((r.age+1)*(r.age+1)) := by
  have e := size r a
  have n : r.classes.length ≤ r.age := by unfold age;omega
  have v : r.age + 1 ≤ (r.age+1)*(r.age+1) := Nat.le_mul_of_pos_left (r.age+1) (Nat.succ_pos r.age)
  simp only [query]
  scalar_charges

end Directory

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

