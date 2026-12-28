import GMP.Near.Micro.Projection

/-!
# Determining the highest differing power by digit scans
-/

namespace GMP.Near.Micro

def peak (n x y : ℕ) :=
  sweep (fun i p => if digit x i = digit y i then p else 2^i) 0 n

def combinePeak (b l h : ℕ) := if h = 0 then l else b*h

variable {d n x y : ℕ}

theorem peak_succ (n x y : ℕ) : peak (n+1) x y =
    if digit x n = digit y n then peak n x y else 2^n := rfl

theorem peak_self (n x : ℕ) : peak n x x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [peak_succ,ite_eq_left rfl,ih]

theorem peak_mod (n x y : ℕ) : peak n (x%2^n) (y%2^n) = peak n x y := by
  suffices ∀ d ≤ n, peak d (x%2^n) (y%2^n) = peak d x y from this n le_rfl
  intro d h
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [peak_succ,peak_succ,digit_of_mod x h,digit_of_mod y h,ih (Nat.le_of_succ_le h)]

theorem Split.peak (h : Split x y d) (lt : d < n) : Micro.peak n x y = 2^d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|low
    · exact ite_eq_right h.digit_ne
    have eq := high_later h.1 low
    rw [digit,digit,eq,ite_eq_left rfl]
    exact ih low

theorem peak_join (d n x y : ℕ) : peak (d+n) x y =
    combinePeak (2^d) (peak d x y) (peak n (high x d) (high y d)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,peak_succ,ih,peak_succ n,digit_add,digit_add]
    by_cases eq : digit (high x d) n = digit (high y d) n
    · rw [ite_eq_left eq,ite_eq_left eq]
    rw [ite_eq_right eq,ite_eq_right eq,combinePeak,ite_eq_right (two_pos n).ne',Nat.pow_add]

theorem peak_lt (n x y : ℕ) : peak n x y < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [peak_succ,Nat.pow_succ]
    split <;> omega

end GMP.Near.Micro
