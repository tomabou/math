import NR53.Magnitude

/-! Bisection on a Boolean test. In the presence of a successful
right endpoint this finds a successful value with an unsuccessful
predecessor. No assumption of monotonicity is needed here. -/
set_option autoImplicit false
namespace NR53.Bisect

def mid (x : ℕ × ℕ) := (x.1+x.2)/2

def shrink (x : ℕ × ℕ) (yes : Bool) : ℕ × ℕ :=
  if yes then (x.1,mid x) else (mid x+1,x.2)

def trace (f : ℕ → Bool) (n : ℕ) :=
  scan (0,n) (fun _ s => shrink s (f (mid s)))

def depth (n : ℕ) := logFactor n + 1
def boundary (f : ℕ → Bool) (n : ℕ) := (trace f n (depth n)).2

variable {n : ℕ} {f : ℕ → Bool}

structure Good (f : ℕ → Bool) (n k : ℕ) (x : ℕ × ℕ) : Prop where
  order : x.1 ≤ x.2
  bound : x.2 ≤ n
  hi : f x.2 = true
  lo : 0 < x.1 → f (x.1-1) = false
  gap : 2^k*(x.2-x.1) ≤ n

theorem Good.next {k x} (h : Good f n k x) :
    Good f n (k+1) (shrink x (f (mid x))) := by
  have a : x.1 ≤ mid x ∧ mid x ≤ x.2 := by have := h.order; unfold mid; omega
  have z : 2*(mid x - x.1) ≤ x.2-x.1 ∧ 2*(x.2-(mid x+1)) ≤ x.2-x.1 := by
    unfold mid; omega
  unfold shrink
  split
  next y =>
    refine ⟨a.1,a.2.trans h.bound,y,h.lo,?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ z.1).trans h.gap
  next y =>
    have b : mid x < x.2 := lt_of_le_of_ne a.2 (fun e => y (e.symm ▸ h.hi))
    refine ⟨b,h.bound,h.hi,fun _ => ?_,?_⟩
    · simp [y]
    · rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ z.2).trans h.gap

theorem spec (h : f n = true) :
    boundary f n ≤ n ∧ f (boundary f n) = true ∧
    (0 < boundary f n → f (boundary f n-1) = false) := by
  have e (k : ℕ) : Good f n k (trace f n k) := by
    induction k with
    | zero => exact ⟨Nat.zero_le _,le_rfl,h,fun h => False.elim (Nat.lt_irrefl _ h),by simp [trace,scan]⟩
    | succ k ih => exact ih.next
  have u := e (depth n)
  have b : n < 2^depth n := by
    unfold depth logFactor
    exact (show n < n+2 by omega).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have r : (trace f n (depth n)).1 = (trace f n (depth n)).2 := by
    by_contra t
    have g := u.order
    exact (not_le.mpr b) ((Nat.le_mul_of_pos_right _ (by omega)).trans u.gap)
  exact ⟨u.bound,u.hi,by unfold boundary; rw [← r]; exact u.lo⟩

end NR53.Bisect
