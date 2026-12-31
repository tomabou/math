import NR53.PaidWhile
import NR53.BisectCost

/-! An integer threshold d is hidden in the proof specification. Pay for only the queries up to the first rejected power of two, with a larger public cap used solely for termination. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Doubling
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → X} {p : I → ℕ → Bool} {T : I → ℝ} {d n : I → ℕ}

def stop (d : ℕ) := Nat.log 2 d + 1
def ceiling (d : ℕ) := 2^stop d

theorem outside (d : ℕ) : d < ceiling d := Nat.lt_pow_succ_log_self (by decide) _

theorem ceiling_le {d : ℕ} (h : 0 < d) : ceiling d ≤ 2*d := by
  rw [ceiling,stop,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')

theorem holds {d k : ℕ} (h : 0 < d) : 2^k ≤ d ↔ k < stop d :=
  ⟨fun y => Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) y),
    fun y => (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_lt_succ y)).trans
      (Nat.pow_log_le_self _ h.ne')⟩

/-! Once a rejected width is available, clip the probe argument there. Bisection then uses the same paid predicate and returns the last admissible integer. -/
def bad (p : ℕ → Bool) (n k : ℕ) := !(p (min k n))

theorem last {p : ℕ → Bool} {d n : ℕ} (a : ∀ k, p k = true ↔ k ≤ d) (u : d < n) :
    Bisect.boundary (bad p n) n - 1 = d := by
  have b (k) : bad p n k = true ↔ d < k := by
    rw [bad,Bool.not_eq_true',← Bool.not_eq_true,a,not_le,lt_min_iff,and_iff_left u]
  have g := Bisect.spec ((b n).mpr u)
  have j := (b _).mp g.2.1
  have l : ¬d < Bisect.boundary (bad p n) n-1 :=
    fun t => Bool.false_ne_true ((g.2.2 (by omega)).symm.trans ((b _).mpr t))
  omega

/-! The public cap need not have small magnitude. Both phases together cost O(d log(d+2) T), where d is the actual threshold and T bounds a unit-width query. -/
def price (t : ℝ) (d : ℕ) := (d:ℝ) * logFactor d * t

end NR53.Doubling
