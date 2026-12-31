import Rank2.Extension.Eval
import Rank2.Generic

/-! Scalar constants, sums and differences in the representation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code
abbrev Two (I : Type) := Both (Block I) (Block I)


def numeral (I : Type) [Fintype I] [DecidableEq I] (b : Bool) : Code A (Block I) :=
  matrix fun i j => .lit (b && decide (i = j))

def plusM (I : Type) [Fintype I] : Code (Two I) (Block I) :=
  matrix fun i j => .add (get .fst i j) (get .snd i j)

namespace Ready

theorem numeral_eval (h : Ready k w) (x : A K) (b : Bool) :
    Eval (numeral I b) x (if b then (1 : Sq I K) else 0) w := by
  refine Eval.weak (w := matCost (Fintype.card I) (Fintype.card I) 1)
    ?_ ((Code.area h.positive le_rfl le_rfl (by decide)).trans h.area)
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  cases b <;> simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]

omit [DecidableEq I] in
theorem plus_eval (h : Ready k w) (A B : Sq I K) :
    Eval (plusM I) (A,B) (A+B) w := by
  refine Eval.weak (w := matCost (Fintype.card I) (Fintype.card I) 9)
    ?_ ((Code.area h.positive le_rfl le_rfl le_rfl).trans h.area)
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  exact ⟨rfl,le_rfl⟩

omit [DecidableEq I] in
theorem minus_eval (h : Ready k w) (A B : Sq I K) :
    Eval Code.minusM (A,B) (A-B) w := by
  have sm (M : Sq I K) : Small none 0 M := fun _ _ => le_rfl
  exact (Eval.of_meets (Code.minusM_meets (sm A) (sm B) h.positive le_rfl le_rfl)).weak h.area

def test (k : Kernels I) : Code (Block I) Flag :=
  .le (.seq k.pivot .fst) (.number 0)

omit [DecidableEq I] in
theorem test_eval (h : Ready k w) (A : Sq I K) :
    Eval (test k) A (decide (A = 0)) (w+2) := by
  obtain ⟨P,⟨he,hw⟩,_⟩ := h.pivot K A
  unfold Eval exec at *
  simp only [test,Code.run,bind_val,bind_work,step,Run.pure,he,add_zero]
  exact ⟨decide_eq_decide.mpr (by rw [Nat.le_zero,rank_zero_iff]),Nat.add_le_add_right hw _⟩

end Ready
end Rank2.Extension
