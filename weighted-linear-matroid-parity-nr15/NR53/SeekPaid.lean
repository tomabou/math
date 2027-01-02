import NR53.PaidWhile
import NR53.BisectCost

/-! Bracket a stopping index by a paid loop. The test need not be monotone on malformed data. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Seek
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → X} {p : I → ℕ → Bool} {T : I → ℝ} {n : I → ℕ}

def checkAt (p : ℕ → Bool) (n k : ℕ) := decide (k < n) && p k

theorem exists_stop (p : ℕ → Bool) (n : ℕ) : ∃ j : ℕ, checkAt p n (2^j) = false :=
  ⟨n,by simp [checkAt,not_lt.mpr (Nat.lt_two_pow_self (n:=n)).le]⟩

def stop (p : ℕ → Bool) (n : ℕ) := Nat.find (exists_stop p n)
def ceiling (p : ℕ → Bool) (n : ℕ) := 2^stop p n

theorem stop_le (p : ℕ → Bool) (n : ℕ) : stop p n ≤ n :=
  Nat.find_min' (exists_stop p n) (by simp [checkAt,not_lt.mpr (Nat.lt_two_pow_self (n:=n)).le])

theorem reject (p : ℕ → Bool) (n : ℕ) : checkAt p n (ceiling p n) = false :=
  Nat.find_spec (exists_stop p n)

/-! Bisection after the bracket uses a number of queries logarithmic in the skipped interval. -/
section

def count (p : ℕ → Bool) (n : ℕ) :=
  Bisect.boundary (fun k => !(checkAt p n k)) (ceiling p n)
def effort (p : ℕ → Bool) (n : ℕ) := stop p n + 1 + logFactor (ceiling p n)

variable {u : ℕ → Bool} {m j k : ℕ}

theorem status (u : ℕ → Bool) (m : ℕ) :
    checkAt u m (count u m) = false ∧
    (0 < count u m → checkAt u m (count u m-1) = true) := by
  have t := Bisect.spec (f:=fun k => !(checkAt u m k)) (n:=ceiling u m) (by simp [reject])
  simpa [count] using t.2

theorem spec (q : checkAt u m 0 = true) : 0 < count u m ∧
    checkAt u m (count u m-1) = true ∧ checkAt u m (count u m) = false := by
  have v := status u m
  have h : 0 < count u m := Nat.pos_of_ne_zero (by
    intro e
    have := v.1
    simp [e,q] at this)
  exact ⟨h,v.2 h,v.1⟩

end

/-! Search expense both in terms of the run length and of the input height. -/
section
variable {u : ℕ → Bool} {m j k : ℕ}

theorem scale (p : ℕ → Bool) (n : ℕ) : effort p n ≤ 2*stop p n + 3 := by
  have w : 0 < ceiling p n := pow_pos (by decide) _
  have l : logFactor (ceiling p n) ≤ stop p n + 2 := by
    apply Nat.le_of_lt_succ
    unfold logFactor
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [show (stop p n+2).succ = stop p n+3 by omega,pow_add]
    change ceiling p n + 2 < ceiling p n * 8
    omega
  unfold effort
  omega

theorem height (p : ℕ → Bool) (n : ℕ) : effort p n ≤ 7*logFactor n := by
  have r : stop p n ≤ logFactor n + 1 := by
    apply Nat.find_min' (exists_stop p n)
    have x : n+2 < 2^(logFactor n+1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    simp [checkAt,show ¬ 2^(logFactor n+1) < n by omega]
  have := logFactor_pos n
  have := scale p n
  omega

theorem local_bound (a : checkAt u m 0 = true)
    (mono : ∀ k j, j ≤ k → checkAt u m k = true → checkAt u m j = true) :
    effort u m ≤ 5*count u m := by
  have v := spec a
  have r : stop u m ≤ count u m := by
    apply Nat.find_min' (exists_stop u m)
    apply Bool.eq_false_iff.mpr
    exact fun h => Bool.false_ne_true (v.2.2.symm.trans
      (mono _ _ (Nat.lt_two_pow_self (n:=count u m)).le h))
  have := scale u m
  omega

theorem empty (p : ℕ → Bool) : effort p 0 ≤ 3 := by
  have := stop_le p 0
  have := scale p 0
  omega

end

end NR53.Seek
