import GMP.Dated.Invoice
import GMP.NearCost.Balance

/-!
# Accounting for the first date and both initial reserves
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

theorem first_charge (F : Thick.Device W Data) (C e D : ℕ) :
    ∃ A : ℕ, ∀ {n m k cap}, Budget.Shape n m k →
      Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
      cap = Capped.cap n k → Dated.charge F n k cap C e D ≤ A*m := by
  obtain ⟨A,all⟩ := NearCost.daily_bound F 0 C e D
  refine ⟨A,?_⟩
  intro n m k cap sh lo eq
  subst cap
  refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (all sh lo))
  unfold NearCost.daily Dated.charge
  omega

theorem setup_bound {w m p s t u x y A B C D r : ℕ}
    (pos : 0 < w) (mw : m ≤ w)
    (opening : p ≤ A*w) (tier : t ≤ B*m)
    (colors : s+x ≤ C*w) (date : u ≤ D*m)
    (reserve : y ≤ (4*r)*w) :
    p+(t+(s+u+1)+1)+1 + x + y ≤ (A+B+C+D+4*r+3)*w := by
  have := tier.trans (Nat.mul_le_mul_left B mw)
  have := date.trans (Nat.mul_le_mul_left D mw)
  simp only [Nat.add_mul]
  omega

end GMP.Daybreak
