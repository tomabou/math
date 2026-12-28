import GMP.Time.Search.Checkpoint

/-!
# The cost of preserving two numerical snapshots

The first run stops just before the successful round and the second
stops at the accepted transition. A second call from the input avoids
any implicit array copy in the snapshot construction.
-/

namespace GMP.Search.Schedule

open GMP.Graphic GMP.Time

variable {n m j C b x y z a r d : ℕ}

def limit (n m C b k : ℕ) := (2*C + 27000) * m * width n + k * (4*b + 1307)

namespace Compact

variable (size : Compact n m)
include size

theorem cost (setup : x + a ≤ (C+23001)*m*width n)
    (execute : y ≤ a + 1 + j*(4*allowance b+27))
    (release : z ≤ C*m*width n)
    (total : r ≤ x + y + z + 55)
    (snapshot : d ≤ 25+161*Tree.capacity n m) :
    r + (d+1) + 1 ≤ limit n m C b j := by
  have positive := size.mpos
  have gap := size.product
  have cap := size.capacity
  simp only [Nat.add_mul,Nat.mul_assoc] at setup release
  simp only [allowance,Nat.mul_add] at execute
  simp only [limit,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

theorem double (setup : x ≤ limit n m C b j) (step : y ≤ limit n m C b (j+1)) :
    1+(x+(y+1)+1)+1 ≤ (4*C+54004)*m*width n + (j+1)*(8*b+2614) := by
  have positive := size.mpos
  have gap := size.product
  simp only [limit,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at setup step ⊢
  rw [show j*(8*b) = 2*(j*(4*b)) by ring]
  omega

theorem span (daily : (b : ℝ) ≤ C * scale n (1/4))
    (out : x ≤ (4*C+54004)*m*width n + (j+1)*(8*b+2614)) :
    (x : ℝ) ≤ (8*C+54004)*search n m j := by
  have bill := Nat.cast_le (α := ℝ) |>.mpr out
  push_cast at bill
  have day := mul_le_mul_of_nonneg_left daily (Nat.cast_nonneg j)
  have one := scale_ge_one size.npos (show 0 ≤ (1 : ℝ)/4 by norm_num)
  have J := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg j)
  have cm : 0 ≤ (C : ℝ)*m*width n := by positivity
  change (x : ℝ) ≤ (8*C+54004)*(m*(width n : ℝ) + (1+j)*scale n (1/4))
  linarith only [bill,day,daily,one,J,cm,Nat.cast_nonneg (α := ℝ) j]

end Compact
end GMP.Search.Schedule
