import Rank2.UniformMM.Digits
import Mathlib.Data.Nat.Log

/-! Compute the tensor depth without an assumed constant-time logarithm. -/
set_option autoImplicit false
namespace Rank2.UniformMM

/-- Fuel `n` is never exhausted too early when d ≥ 2. Until x exceeds
the requested scale the counter increases and x is replaced by d*x.
The extra five units cover the branch, loop and counter instructions. -/
def grow (d n : ℕ) : ℕ → ℕ → Count ℕ
  | 0, _ => ⟨0,1⟩
  | k+1, x =>
    if n < x then ⟨0,2⟩ else
    let v := copies x 0 d
    let p := grow d n k v.val
    ⟨p.val+1,p.work+v.work+5⟩

def clock (d n : ℕ) := grow d n n 1

variable {d n x t k : ℕ}

theorem grow_work (d n k x : ℕ) :
    (grow d n k x).work ≤ (3*d+6)*((grow d n k x).val+1) := by
  induction k generalizing x with
  | zero => simp [grow]
  | succ k ih =>
    rw [grow]
    split
    · simp
    · have hb := ih (copies x 0 d).val
      dsimp only
      rw [copies_work, Nat.mul_succ]
      omega

theorem grow_val (hk : t ≤ k) (hhi : n < d^t*x) (hlo : ∀ l, l < t → d^l*x ≤ n) :
    (grow d n k x).val = t := by
  induction t generalizing k x with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp only [pow_zero, one_mul] at hhi; simp [grow,hhi]
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hx : x ≤ n := by simpa using hlo 0 (by omega)
      rw [grow, ite_eq_right (Nat.not_lt_of_ge hx)]
      dsimp only
      rw [copies_val, Nat.zero_add, Nat.mul_comm x]
      congr 1
      apply ih (by omega)
      · simpa only [pow_succ, mul_assoc] using hhi
      · intro l hl
        simpa only [pow_succ, mul_assoc] using hlo (l+1) (by omega)

theorem clock_val (hd : 2 ≤ d) (hn : 0 < n) :
    (clock d n).val = Nat.log d n + 1 := by
  have ht : Nat.log d n < n := Nat.log_lt_of_lt_pow hn.ne'
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd _))
  apply grow_val ht
  · simpa using Nat.lt_pow_succ_log_self (by omega : 1 < d) n
  · intro l hl
    rw [mul_one]
    exact (Nat.pow_le_pow_right (by omega : 0 < d) (show l ≤ Nat.log d n by omega)).trans
      (Nat.pow_log_le_self _ hn.ne')

end Rank2.UniformMM
