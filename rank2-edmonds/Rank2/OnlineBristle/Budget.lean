import Rank2.OnlineBristle.Pivot

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {D ε : ℝ}

theorem enough (hd : 0 < D) (hε : 0 < ε) (m k : ℕ) :
    10*m ≤ capacity (D+80) ε m k := by
  unfold capacity
  apply (Nat.cast_le (α:=ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  have h₁ : (1:ℝ) ≤ 2*width k := by exact_mod_cast (show 1 ≤ 2*width k by unfold width; omega)
  have h₂ := Real.one_le_rpow h₁ (show 0 ≤ 1/4+ε by positivity)
  calc
    (10:ℝ) * m ≤ (D+80+20)*(2*m+2*width k) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) (width k)]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h₂

theorem totalCost (hd : 0 < D) (hε : 0 < ε)
    (g : I → ℕ) [Fintype I] (ht : ∑ i, g i ≤ n) (hu : Fintype.card I ≤ m) :
    ∑ i, (3*n + (g i*capacity (D+80) ε m k-10*m*g i)) ≤ n*capacity (D+80) ε m k := by
  set v := capacity (D+80) ε m k
  have hn := enough hd hε m k
  have he (i : I) : g i * v - 10*m*g i = g i * (v-10*m) := by rw [Nat.mul_comm (10*m),Nat.mul_sub]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.sum_mul]
  have h₁ := Nat.mul_le_mul_right (v-10*m) ht
  have h₂ := Nat.mul_le_mul_right (3*n) hu
  have h₃ : n * (v-10*m) + n*(10*m) = n*v := by rw [← Nat.mul_add,Nat.sub_add_cancel hn]
  nlinarith

end Rank2.OnlineBristle

