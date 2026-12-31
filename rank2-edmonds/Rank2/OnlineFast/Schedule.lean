import Rank2.OnlineFast.Tower
import Rank2.Online.Range
import Rank2.UniformMM.Clock

/-! The smallest strict power of the radix. Each step multiplies the
current length once. The zero-length request needs no special caller. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online
variable {d n x t k : ℕ}

def climb (k n : ℕ) : ℕ → ℕ → Run (ℕ × ℕ)
  | 0, x => .step (0,x) 8
  | i+1, x =>
    if n < x then .step (0,x) 8 else
    let r := climb k n i (k*x)
    ⟨(r.val.1+1,r.val.2),r.work+16,0⟩

def schedule (k n : ℕ) := climb k n n 1

theorem climb_spec (k n i x : ℕ) :
    let r := climb k n i x
    r.val.1 = (UniformMM.grow k n i x).val ∧ r.val.2 = k^r.val.1*x ∧
      r.work ≤ 16*i+8 ∧ r.peak = 0 := by
  induction i generalizing x with
  | zero => simp [climb,Run.step,UniformMM.grow]
  | succ i ih =>
    obtain ⟨ha,hb,hc,-⟩ := ih (k*x)
    simp only [climb,UniformMM.grow,UniformMM.copies_val,Nat.zero_add,Nat.mul_comm x k]
    split
    · simp [Run.step]
    · simp only [ha,hb,pow_succ,mul_assoc,true_and,and_true]
      omega

def depth (k n : ℕ) := (schedule k n).val.1

theorem schedule_eq (k n : ℕ) : (schedule k n).val = (depth k n,span k (depth k n)) := by
  have h := (climb_spec k n n 1).2.1
  rw [Nat.mul_one] at h
  exact Prod.ext rfl (h.trans (span_pow ..).symm)

theorem schedule_work (k n : ℕ) : (schedule k n).work ≤ listCost 1 n :=
  (climb_spec k n n 1).2.2.1.trans (Listing.base_fee _)

theorem schedule_peak (k n : ℕ) : (schedule k n).peak = 0 := (climb_spec k n n 1).2.2.2

theorem depth_eq (hk : 2 ≤ k) (hn : 0 < n) :
    depth k n = Nat.log k n+1 :=
  (climb_spec k n n 1).1.trans (UniformMM.clock_val hk hn)

theorem depth_bounds (hk : 2 ≤ k) (hn : 0 < n) :
    n ≤ span k (depth k n) ∧ span k (depth k n) ≤ k*n := by
  rw [span_pow,depth_eq hk hn]
  refine ⟨(Nat.lt_pow_succ_log_self (by omega : 1 < k) _).le,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

end Rank2.OnlineFast

