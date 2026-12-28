import GMP.Panels.Schedule.Movement
import GMP.Panels.Schedule.Quote

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

open GMP.Panels.FrozenChart.Numeric

variable {D K : ℝ}

theorem estimate_le (n m k cap e g f t r : ℕ) :
    estimate n m k cap e g f t r ≤ fixed n m k e f t + r + daily k e g f*days m k cap := by
  have extra := Nat.mul_le_mul_right (days m k cap)
    (Nat.le_add_right (f*(k+1) + g + 443*(k+2) + 4) (2*e*(k+1)*(k+1)))
  unfold estimate fixed daily
  dsimp only
  unfold days at *
  unfold countCap
  omega

/-- All-day credit and transition costs are already combined. -/
theorem Shape.closed (h : Shape n m k) (nn : 0 ≤ K)
    (base : ((p+r+g*days m k (Capped.cap n k) : ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1))
    (entry : (e:ℝ) ≤ K*scalar n (2*k+1) c)
    (tariff : (f:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1))
    (price : (t:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1)) :
    ((p+estimate n m k (Capped.cap n k) e g f t r:ℕ):ℝ) ≤
      (100000+901*K)*Outer.rate n m c (2*k+1) := by
  exact (Nat.cast_le.mpr (Nat.add_le_add_left (estimate_le _ _ _ _ _ _ _ _ _) p)).trans
    (h.promote nn base entry tariff price)

/-- A separate per-success price can be supplied instead, with the
constant of the universal motion bound chosen once by motion_rate. -/
theorem Shape.priced (h : Shape n m k) (major : 1 ≤ D) (match_cost : Match c D)
    (nn : 0 ≤ K) (base : ((p+r : ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1))
    (move : (g:ℝ) ≤ K*motion n (2*k+1) c)
    (entry : (e:ℝ) ≤ K*scalar n (2*k+1) c)
    (tariff : (f:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1))
    (price : (t:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1)) :
    ((p+estimate n m k (Capped.cap n k) e g f t r:ℕ):ℝ) ≤
      (100000+901*((1+D)*K))*Outer.rate n m c (2*k+1) := by
  exact (Nat.cast_le.mpr (Nat.add_le_add_left (estimate_le _ _ _ _ _ _ _ _ _) p)).trans
    (h.include_motion major match_cost nn base move entry tariff price)

export Shape (closed priced)

end GMP.Panels.Budget

