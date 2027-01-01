import FastLDMI.MM.PivotRun

/-!
The nonrecursive outer code uses at most two products of dimensions
bounded by the padded width, and at most a quadratic number of elementary
instructions. The same upper bound works for either elimination output.
-/

namespace FastLDMI.MM.Schur
open Expr

variable {F : Type} [Field F] [DecidableEq F] {m n h : ℕ}

def budget (s : Seed) (F : Type) [Field F] (m n h : ℕ) :=
  recCost s F h + 27*h +
    s.work F (width h) m m n + s.work F (width h) n n m + 1000*width h^2

theorem reportTime_le (s : Seed) (F : Type) [Field F] (hm : m ≤ width h) (hn : n ≤ width h) :
    13 + 27*h + reportTime s F m n h ≤ budget s F m n h := by
  have h1 : 1 ≤ width h := width_pos _
  have h2 : width h ≤ width h ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h1
  have h3 : n*m ≤ width h ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn hm
  have h4 : m*n ≤ width h ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm hn
  unfold reportTime solveTime Counts.crop loopCost budget
  ring_nf
  omega

theorem pivotTime_le (s : Seed) (F : Type) [Field F] (hm : m ≤ width h) :
    13 + 27*h + pivotTime s F m h ≤ budget s F m m h := by
  have h1 : 1 ≤ width h := width_pos _
  have h2 : width h ≤ width h ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h1
  have h3 : m^2 ≤ width h ^ 2 := Nat.pow_le_pow_left hm _
  unfold pivotTime solveTime Counts.crop plan loopCost budget
  ring_nf
  omega

theorem generalized_le {s : Seed} (hs : Good s) (A : Rect F m n) :
    (generalized s A).cost ≤ budget s F m n (depth m n) := by
  rw [generalized_cost hs]
  apply le_trans _ (reportTime_le s F (fits m n).1 (fits m n).2.1)
  unfold reportTime
  omega

theorem eliminate_le {s : Seed} (hs : Good s) (A : Rect F m n) :
    (eliminate s A).cost ≤ budget s F m n (depth m n) := by
  rw [eliminate_cost hs]
  exact reportTime_le s F (fits m n).1 (fits m n).2.1

theorem principal_le {s : Seed} (hs : Good s) (b : Flags m) (A : Sq F m) :
    (principal s b A).cost ≤ budget s F m m (depth m m) := by
  rw [principal_cost hs]
  exact pivotTime_le s F (fits m m).1

end FastLDMI.MM.Schur
