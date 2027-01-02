import NR53.CountIndexTable
import NR53.SlotBlockIndex

/-! To invert the order statistic, sum the left siblings seen on the upward path to the block root. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}

def addSide (B : Board) (r : ℕ) (y : ℕ × ℕ) :=
  (y.1/2,if y.1%2 = 0 then y.2 else size (B r (y.1-1)) + y.2)

def along (B : Board) (a : ℕ) := scan (a,0) (addSide B)
def prefixAt (B : Board) (h a : ℕ) := (along B a h).2

theorem Counts.along (c : Counts H S B) (a : ℕ) (e : h ≤ H) :
    OrderTree.along B a h = (idx a h,before (block S h (idx a h)) a) := by
  induction h with
  | zero => rw [idx_zero,before_leaf];rfl
  | succ h ih =>
    rw [show OrderTree.along B a (h+1) = addSide B h (OrderTree.along B a h) from rfl,ih (by omega)]
    have t : idx a (h+1) = idx a h / 2 := by rw [idx_add];simp [idx]
    simp only [addSide,t,Prod.mk.injEq,true_and]
    split_ifs with l
    · have z : idx a h = 2*(idx a h/2) := by omega
      rw [before_left S z,← z]
    have z : idx a h = 2*(idx a h/2)+1 := by omega
    rw [before_right S z,c h (by omega),show idx a h-1=2*(idx a h/2) by omega,← z]

theorem Counts.prefix (c : Counts H S B) (a : ℕ) (e : h ≤ H) :
    prefixAt B h a = before (block S h (idx a h)) a := by
  rw [prefixAt,c.along a e]

end NR53.OrderTree
