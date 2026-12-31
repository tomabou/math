import Rank2.OnlineBatch.Root
import Rank2.OnlineBatch.TrialRun

/-! Every dictionary depth in the large-gap stage is bounded by a
fixed multiple of the logarithm of the original stage dimensions. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch
open Large.Batch.Scale

theorem limit_product (x y : ℕ) : limit (x*y) ≤ limit x+limit y := by
  have hh : x*y < 2^((Nat.log 2 x+1)+(Nat.log 2 y+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
      (Nat.lt_pow_succ_log_self (by decide) _)
  have := Nat.log_lt_of_lt_pow' (by omega) hh
  unfold limit
  omega

theorem limit_power (x j : ℕ) : limit (x^j) ≤ 2+j*limit x := by
  induction j with
  | zero => simp [limit]
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    have := limit_product (x^i) x
    omega

theorem limit_sum (x y : ℕ) : limit (x+y) ≤ limit x+limit y+1 := by
  rcases Nat.le_total x y with h|h
  · have := (limit_mono (show x+y≤y*2 by omega)).trans (limit_twice _)
    omega
  have := (limit_mono (show x+y≤x*2 by omega)).trans (limit_twice _)
  omega

theorem radial (Q m : ℕ) :
    limit (size Q m) ≤ limit Q + limit m + 4 := by
  have h := (limit_mono (integer Q m)).trans (limit_sum Q (width m))
  have hg : limit 1 = 2 := by decide
  have hl : limit (width m) ≤ limit 1 + limit m+1 := limit_sum 1 m
  omega

def multiplier (Q k : ℕ) := (limit Q+10)*1000000+k+65536

theorem required (Q k d n p m : ℕ) :
    allowance m (size Q m) k + 1024 + 32 ≤ multiplier Q k * limit (d+n+p+m) := by
  let r := size Q m
  have hq : limit r ≤ limit Q + limit m + 4 := radial Q m
  have h₁ : limit 1 = 2 := by decide
  have h₂ : limit 2 = 3 := by decide
  have h₃ : limit 3 = 3 := by decide
  have h₄ : limit 4 = 4 := by decide
  have hx := limit_power r 739
  have hy := limit_power r 16
  have hv := limit_product 3 (r^16)
  have hz : limit (bands r) ≤ limit (3*r^16)+limit 2+1 := by
    rw [bands_eq];exact limit_sum _ _
  have ht := limit_product (bands r) 2
  have hw : limit (width m) ≤ limit 1+limit m+1 := limit_sum 1 m
  have hh := limit_product 4 (width m)
  have hb := limit_product (bands r) (4*width m)
  have hm := limit_product m 2
  have hu := limit_mono (show m≤d+n+p+m by omega)
  have hl : 1 ≤ limit (d+n+p+m) := by unfold limit;omega
  have ha := Nat.le_mul_of_pos_right (limit Q * 1000000 + k + 65536) hl
  have he : multiplier Q k = limit Q * 1000000 + k + 65536 + 10000000 := by
    unfold multiplier
    omega
  rw [he,Nat.add_mul]
  unfold allowance
  unfold r at *
  omega

end Rank2.Online.Batch
