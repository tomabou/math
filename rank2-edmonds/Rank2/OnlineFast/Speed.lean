import Rank2.OnlineFast.Multiply
import Rank2.OnlineFast.Bound
import Rank2.OnlineMatrix.Rate
import Rank2.UniformElim.Strassen
import Rank2.Fast.Convolution

/-! Uniform numerical algorithms indexed by just one radix. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {k : ℕ} {ε : ℝ}

def Family (k : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d n : ℕ, 2*k ≤ d → 0 < n → ∃ (w : ℕ),
      Multiplies (multiply k d n) w P ∧ (w:ℝ) ≤ D*(n:ℝ)^(1+ε)

theorem inverted (hk : 2 ≤ k) : ∃ w G, Elim.Gauss (invert k) w (4*(2*k)) G := by
  obtain ⟨C,D,_,_,_,hh⟩ := UniformElim.strassen
  obtain ⟨w,h,_⟩ := Online.Ordinal.inverse_speed (I:=Fin (2*k)) (J:=Fin (2*k)) hh
    (show 0 < 2*k by omega) (by norm_num) (Fintype.card_fin _).le (Fintype.card_fin _).le
  exact ⟨w,_,h⟩

theorem family (hk : 2 ≤ k) (hε : 0 < ε) (he : ((2*k : ℕ):ℝ) < (k:ℝ)^(1+ε)) :
    ∃ D P, 0 < D ∧ Family k ε D P := by
  obtain ⟨w,G,hq⟩ := inverted hk
  obtain ⟨P,hP⟩ := extra_bits k G hk
  obtain ⟨D,hD,ht⟩ := MM.absorb (costC k) (Nat.cast_nonneg _) he
  let U : ℝ := keyW k w + 16*(k:ℝ) + D*(k:ℝ)^(1+ε)
  refine ⟨U,P,by unfold U; positivity,?_⟩
  intro d n hd hn
  rw [multiply,dite_eq_left hd]
  let t := depth k n
  have ⟨hlow,hhi⟩ := depth_bounds hk hn
  rw [span_pow] at hhi
  have hp := tower_ok k t hk
  have hu : 1 ≤ 4*(stageC k^2)^t :=
    (one_le_pow₀ (one_le_pow₀ (stageC_pos k))).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨_,extend_ok hq hd hlow hp hu (fun b h => hP n t b h hhi),?_⟩
  have hcost : ((costC k*(t+1)*(2*k)^t:ℕ):ℝ) ≤ D*(k:ℝ)^(1+ε)*(n:ℝ)^(1+ε) := by
    calc
      _ ≤ D*((k:ℝ)^(1+ε))^t := by
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using ht t
      _ = D*((k:ℝ)^t)^(1+ε) := by
        rw [← Real.rpow_mul_natCast (by positivity),
          ← Real.rpow_natCast_mul (by positivity),mul_comm (1+ε)]
      _ ≤ D*((k:ℝ)*n)^(1+ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)) hD.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ) ≤ (n:ℝ)^(1+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : (1:ℝ) ≤ 1+ε)
  have h₃ : ((k^t:ℕ):ℝ) ≤ k*(n:ℝ)^(1+ε) :=
    (show ((k^t:ℕ):ℝ) ≤ k*(n:ℝ) by exact_mod_cast hhi).trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [span_pow]
  unfold U
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,add_mul]
  exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) (h₁.trans h₂))
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (by norm_num))) hcost

end Rank2.OnlineFast
