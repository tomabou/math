import NR15.Flag.StackPool
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments.Stack
open NR53 NR15.Tenure Finset
variable {d i j l k m s : ℕ} {E : Mem ℕ}


variable {E' E'' : Mem ℕ} {x y x' y' z R q : ℕ}

def Flow (d : ℕ) (E E' : Mem ℕ) (inc paid : ℕ) :=
  pool (d+2) E' + paid ≤ pool (d+2) E + inc

namespace Flow

theorem same (d : ℕ) (E : Mem ℕ) : Flow d E E 0 0 := le_rfl

theorem pushed (E : Mem ℕ) (h : i ≤ d) : Flow d E (push E i) 0 0 := by
  unfold Flow
  have := pool_push E h
  omega

theorem popped (E : Mem ℕ) (h : i ≤ d) : Flow d E (pop E i) 1 (E i) :=
  (pool_pop E h).le

theorem advanced (d : ℕ) (E : Mem ℕ) : Flow d E (direct E) 1 0 := by
  simp [Flow,pool_direct]

theorem seq (a : Flow d E E' x y) (b : Flow d E' E'' x' y') :
    Flow d E E'' (x+x') (y+y') := by unfold Flow at *;omega

theorem mono (a : Flow d E E' x y) (u : x ≤ x') (v : y' ≤ y) :
    Flow d E E' x' y' := by unfold Flow at *;omega

theorem next (a : Flow d E E' x y) (s : Safe d m E) (u : x ≤ d+3) : Safe d (m+1) E' := by
  unfold Safe at *
  unfold Flow at a
  rw [mul_add,mul_one]
  omega

theorem cost (a : Flow d E E' x y) (h : R*R ≤ q) (u : x ≤ d+3)
    (z₀ : z ≤ q + R*R*y) :
    z + R*R*pool (d+2) E' ≤ (d+5)*q + R*R*pool (d+2) E := by
  have k := Nat.mul_le_mul_left (R*R) a
  rw [mul_add,mul_add] at k
  have w : R*R*x ≤ (d+3)*q := by rw [mul_comm];exact Nat.mul_le_mul u h
  rw [show d+5=d+3+2 by omega,add_mul]
  omega

end Flow

variable {F : Type} [Field F] [DecidableEq F]
theorem fixed_push : Fixed F (fun x : Mem ℕ × ℕ => push x.1 x.2) := by circuit
theorem fixed_pop : Fixed F (fun x : Mem ℕ × ℕ => pop x.1 x.2) := by circuit
theorem fixed_direct : Fixed F direct := by circuit
theorem fixed_empty {α : Type} : Fixed F (fun _ : α => empty) := by circuit

end NR15.Payments.Stack

