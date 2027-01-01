import FastLDMI.LiveMM
import FastLDMI.Execution.Tables.Grid

/-! Reuse the exact Platter comparison, selection time and chosen bank entry. -/

namespace FastLDMI.Audit.LiveTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open MM.Schur (Rect Sq)
open Coefficients (fee)
noncomputable section

open Platter.Grid (choose Eligible)
variable {p : MM.Bank} {N n b f : ℕ} {K : Type} [Field K]

def grid (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    MM.Result (Rect K n b) :=
  let i := choose p.steps N b
  let v := LiveMM.multiply (p.seeds i.val) N A B
  ⟨Matrix.of v.value,1+1+(i.time+1+(3+1+(1+v.cost+1+1)))⟩

theorem grid_eq (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    grid p N A B = CheckedTables.grid p N A B := by
  simp only [grid,CheckedTables.grid,LiveMM.multiply_exact,MatrixLoops.multiply_exact]

theorem grid_exact (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    (grid p N A B).value = (Platter.Grid.run p N A B).val ∧
    (grid p N A B).cost = (Platter.Grid.run p N A B).time := by
  rw [grid_eq]
  exact CheckedTables.grid_exact _ _ _ _

def Grid (p : MM.Bank) (N f : ℕ) : Prop :=
  ∀ (K : Type) [Field K] {n b w : ℕ}, n ≤ N → Eligible N b w →
    ∀ (A : Rect K n b) (B : Sq K b),
      let i := choose p.steps N b
      let r := grid p N A B
      r.value = (Platter.Grid.run p N A B).val ∧
      r.cost = (Platter.Grid.run p N A B).time ∧ r.value = A * B ∧
      10 + i.time + fee (p.seeds i.val).tables < r.cost ∧ r.cost ≤ f*N*b*w

theorem grid_ok (h : CheckedTables.Grid p N f) : Grid p N f := by
  intro F _ j k w a r X Y
  simpa only [grid_eq] using h F a r X Y

end
end FastLDMI.Audit.LiveTables
