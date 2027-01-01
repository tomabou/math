import FastLDMI.MatrixLoops
import FastLDMI.UniformCost

/-! # Tables in the compiled program and their scalar implementations -/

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

open MM.Schur (Rect Sq)
variable {s : MM.Seed} {g : MM.Kernels} {ε x y z t C S T B : ℝ}

/-- An execution by the scalar counter loops using this specific table.
The dimensions and exponents on the hypotheses are analysis data. -/
def Rectangular (s : MM.Seed) (x y z t C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] {N m n k : ℕ}, 1 ≤ N → m ≤ ⌈(N:ℝ)^x⌉₊ →
    n ≤ ⌈(N:ℝ)^y⌉₊ → k ≤ ⌈(N:ℝ)^z⌉₊ → ∀ (X : Rect F m k) (Y : Rect F k n),
      let v := multiply s N X Y
      v = s.run N X Y ∧ Matrix.of v.value = X * Y ∧
      fee s.tables < v.cost ∧ (v.cost:ℝ) ≤ C * (N:ℝ)^t

theorem rectangular (h : MM.Certified s x y z t C) : Rectangular s x y z t C := by
  intro F _ N m n k p u v w X Y
  obtain ⟨a,b⟩ := h.valid p u v w X Y
  dsimp only
  rw [multiply_exact]
  refine ⟨rfl,?_,seed_paid s N X Y,b⟩
  rw [a]
  ext i j
  rw [Matrix.mul_apply]
  rfl

/-- The two fixed rectangular tables, variable-width products, the
generalized inverse and compact pivot use one set of literal tables. -/
def Family (g : MM.Kernels) : Prop :=
  ∃ ε S T B C : ℝ, 0 < ε ∧ 0 < S ∧ 0 < T ∧
    Rectangular g.wide 1 1 1 (9/4+ε) S ∧
    Rectangular g.thin 1 1 (1/2) (2+ε) T ∧
    Audit.MatrixLoops.Checked g ε B C

theorem family (h : MM.Realizes g ε S T B C) : Family g :=
  ⟨ε,S,T,B,C,h.positive,h.wide.pos,h.thin.pos,rectangular h.wide,
    rectangular h.thin,Audit.MatrixLoops.checked h⟩

end
end FastLDMI.CheckedTables
