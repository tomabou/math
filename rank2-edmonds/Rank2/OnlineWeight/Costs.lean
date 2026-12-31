import Rank2.OnlineWeight.Source
import Rank2.OnlineFast.AvoidBound
import Rank2.Prime.Provisioned

set_option autoImplicit false
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight _root_.Rank2.Prime.Provision
variable {d m : ℕ} {A B : Wire}


open Numeric.Flash Polynomial
variable {ε D : ℝ} {k : ℕ} {P : ℕ[X]} {b : UniformMM.Config}

def guardSize (k : ℕ) := (2*k+Fast.allowance 7)*5

theorem guardBound :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ D : ℝ, ∃ P : ℕ[X], 0 < D ∧
    ∀ d m : ℕ, guardSize k * width m ^ 2 ≤ d → ∃ w,
      Fast.Avoids (OnlineFast.avoidRows k d (count m) 7) w P ∧
      (w:ℝ) ≤ D*(width m:ℝ)^((9:ℝ)/4) := by
  obtain ⟨k,hk⟩ := OnlineFast.radix_for (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨D,P,hD,f⟩ := OnlineFast.avoidance 7 hk
  refine ⟨k,hk.min,D*5^((9:ℝ)/8),P,by positivity,?_⟩
  intro d m hd
  unfold guardSize at hd
  rw [Nat.mul_assoc] at hd
  obtain ⟨w,hq,hw⟩ := f d (count m) ((Nat.mul_le_mul_left _ (count_size m)).trans hd)
  rw [show (1:ℝ)+1/8=9/8 by norm_num] at hw
  refine ⟨w,hq,hw.trans ?_⟩
  have hh : (width (count m):ℝ) ≤ 5*(width m:ℝ)^2 := by exact_mod_cast count_size m
  have hu := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 9/8)
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul (by positivity),
    show ((2:ℕ):ℝ)*(9/8) = 9/4 by norm_num] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hD.le


theorem weightBound (he : 0 < ε) (need : Bool) (hD : 0 < D)
    (hL : OnlineBool.Works b k D P (9/4+ε)) :
    ∃ E : ℝ, ∃ Q : ℕ[X], 0 < E ∧ ∀ d m : ℕ, 2*k ≤ d → ∃ w,
      (need = true → ∀ (o : Fin m) (r : Rule), WeightCorrect r
        (Weight.run (cutoff m) (root m) o (OnlineBool.library b k d m) r) w Q) ∧
      (w:ℝ) ≤ E*(width m:ℝ)^(Star.exponent need ε) := by
  cases need
  · exact ⟨1,0,by norm_num,fun _ _ _ => ⟨0,by simp,by rw [Nat.cast_zero]; positivity⟩⟩
  obtain ⟨Q,hQ⟩ := Weight.bits P
  have hg : Growth (Bill.size (ε := ε) (D := D)) (9/4+ε) Bill.time :=
    ⟨D,hD,fun a => a.bound⟩
  obtain ⟨E,hE,h⟩ := total_growth he hg
  refine ⟨E,Q,hE,fun d m hd => ?_⟩
  obtain ⟨w,h₁,h₂⟩ := hL d m hd
  exact ⟨_,fun _ o r => correct o h₁ r (Weight.slots m) (hQ d m),h ⟨m,w,h₂⟩⟩

end Rank2.OnlineWeight

