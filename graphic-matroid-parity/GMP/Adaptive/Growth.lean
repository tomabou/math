import GMP.Compact.Budget
import GMP.Compact.Selection

/-!
# Paying for every trial out of a linear allowance

If k grows by one above L, the volume condition requires the original
input to be four times as large. This pays for the new trials and for
the longer scans inside each trial. No power in this estimate is an
instruction for selecting a branch.
-/

namespace GMP.Adaptive

theorem square (k : ℕ) : (k+1)^2 ≤ 3*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (2 : ℕ) k]
    rcases k with _|_|k
    · decide
    · decide
    generalize 2^(k+1+1) = t at ih ⊢
    nlinarith [Nat.zero_le k]

theorem each (a k : ℕ) (ha : a ≤ 4*k) :
    Screen.overhead a k ≤ 224*(k+1)^2 := by
  have hw : Time.width a ≤ 2*a := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have bound := Nat.mul_le_mul_left k (show Time.width a ≤ 8*k by omega)
  unfold Screen.overhead
  nlinarith

theorem trials (a k : ℕ) (ha : a ≤ 4*k) :
    Shortcut.limit k a k ≤ 14112*4^k := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have h : 5 + Enumerate.factor k ≤ 21*2^k := by unfold Enumerate.factor; omega
  unfold Shortcut.limit
  have z := (each a k ha).trans (Nat.mul_le_mul_left 224 (square k))
  refine (Nat.mul_le_mul h z).trans ?_
  rw [show (4:ℕ) = 2 * 2 by decide,mul_pow]
  exact le_of_eq (by ring)

theorem gate_bound (k L s : ℕ) (admit : 4^(k-L) ≤ s) : 4^k ≤ 4^L * s :=
  calc
    _ ≤ 4^(L+(k-L)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ admit

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- Every intermediate trial count is bounded by a linear function
of the original dimensions. -/
theorem counter (L j : ℕ) (allow : 4^(G.retained.card-L) ≤ n+m+1)
    (hj : j ≤ G.retained.card) :
    2^j ≤ 4^L * (n+m+1) := by
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj)
    ((Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 4) _).trans (gate_bound _ _ _ allow))

theorem linear (L : ℕ) (allow : 4^(G.retained.card-L) ≤ n+m+1) :
    Shortcut.limit G.retained.card G.active.card G.retained.card ≤ 14112*4^L*(n+m+1) := by
  rw [Nat.mul_assoc 14112]
  exact (trials _ _ G.active_le_four).trans (Nat.mul_le_mul_left _ (gate_bound _ _ _ allow))

end GMP.Adaptive
