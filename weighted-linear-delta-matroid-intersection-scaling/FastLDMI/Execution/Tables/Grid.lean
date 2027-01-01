import FastLDMI.Execution.Tables.Core

/-! # Counter multiplication after an integer comparison of short dimensions -/

open Matrix Finset LDMI
namespace FastLDMI.CheckedTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Audit.MatrixLoops
open Audit.Coefficients (fee)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3800
set_option maxHeartbeats 310000

open Platter.Grid (choose Eligible)
open MM.Schur (Rect Sq)
variable {p : MM.Bank} {N n b f : ℕ} {K : Type} [Field K]

def grid (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    MM.Result (Rect K n b) :=
  let i := choose p.steps N b
  let v := multiply (p.seeds i.val) N A B
  ⟨Matrix.of v.value,1+1+(i.time+1+(3+1+(1+v.cost+1+1)))⟩

theorem grid_exact (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    (grid p N A B).value = (Platter.Grid.run p N A B).val ∧
    (grid p N A B).cost = (Platter.Grid.run p N A B).time := by
  simp only [grid,multiply_exact]
  exact ⟨rfl,rfl⟩

def Grid (p : MM.Bank) (N f : ℕ) : Prop :=
  ∀ (K : Type) [Field K] {n b w : ℕ}, n ≤ N → Eligible N b w →
    ∀ (A : Rect K n b) (B : Sq K b),
      let i := choose p.steps N b
      let r := grid p N A B
      r.value = (Platter.Grid.run p N A B).val ∧
      r.cost = (Platter.Grid.run p N A B).time ∧ r.value = A * B ∧
      10 + i.time + fee (p.seeds i.val).tables < r.cost ∧ r.cost ≤ f*N*b*w

theorem grid_ok (d : Platter.Grid.Program p N f) : Grid p N f := by
  intro K _ n b w h c A B
  obtain ⟨e,t⟩ := grid_exact p N A B
  obtain ⟨m,u⟩ := d h c A B
  refine ⟨e,t,e.trans m,?_,t.le.trans u⟩
  have v := seed_paid (p.seeds (choose p.steps N b).val) N A B
  simp only [grid,multiply_exact]
  omega

end
end FastLDMI.CheckedTables
