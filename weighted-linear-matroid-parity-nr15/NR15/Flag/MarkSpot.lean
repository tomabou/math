import NR15.Flag.OrderedUnique
import NR15.Flag.OrderedGrow
import NR15.Flag.Coverage

/-! A one-bit order status and three prices transport the actual
retirement witness through any surviving segment of a chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Marks
open Pf.Tag.Setting

structure Spot where
  earlier : Prop
  pivot : ℤ
  cost : ℤ
  arm : ℤ

def moves (x y : Spot) (L k : ℕ) (hit : Prop) :=
  Advance L k hit x.earlier y.earlier

def paid (x y : Spot) (k : ℕ) (hit : Prop) :=
  x.arm = y.arm ∧ ∃ t, Price.Bound x.arm x.pivot x.cost y.pivot y.cost t k hit

variable {n L : ℕ} {u : ℕ → ℕ} {hit : ℕ → Prop} {w : ℕ → Spot}

theorem ordinal (h : ∀ i < n, moves (w i) (w (i+1)) L (u i) (hit i)) :
    Assembly.Walk n L u hit :=
  Or.inl ⟨⟨fun _ => Unit,fun i _ => (w i).earlier,(),fun i a _ => ⟨(),h i a⟩⟩⟩

theorem grades (h : ∀ i < n, paid (w i) (w (i+1)) (u i) (hit i)) :
    Assembly.Walk n 1 u hit := by
  have key (i : ℕ) (a : i ≤ n) : (w 0).arm = (w i).arm := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (h i a).1
  refine Or.inr ⟨rfl,⟨fun _ => Unit,(w 0).arm,fun i => (w i).pivot,
    fun i _ => (w i).cost,(),?_⟩⟩
  intro i m _
  rw [key i m.le]
  exact ⟨(),(h i m).2⟩

end NR15.Flag.Marks
