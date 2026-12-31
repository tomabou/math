import Rank2.Prime.Supply
import Rank2.Fast.AvoidBound

/-! Provisioning the optional weighted library and the constant-degree avoidance call. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Provision
open Numeric.Flash Polynomial
open Star.Scout (seekW probeW probeH)
variable {d m : ℕ} {P Q R : ℕ[X]} {ε s D : ℝ} {need : Bool}

def Combined (need : Bool) (ε : ℝ) :=
  ∃ c : ℕ, ∃ D : ℝ, ∃ P : ℕ[X], 0 < D ∧
    ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ (q : Rule → WeightCode d m) (w : ℕ),
      (need = true → ∀ r, WeightCorrect r (q r) w P) ∧
      (w:ℝ) ≤ D*(width m:ℝ)^(Star.exponent need ε)

theorem expand {r : Rule} {q : WeightCode d m} {w u : ℕ}
    (hq : WeightCorrect r q w P) (hw : w ≤ u) (hp : ∀ n, P.eval n ≤ Q.eval n) :
    WeightCorrect r q u Q := by
  intro K _ _ g h z W h₁ h₂ h₃ h₄ h₅ h₆
  exact (hq K g h z W h₁ h₂ h₃ h₄ h₅ h₆).weaken hw (hp _)

theorem combine (he : 0 < ε) (need : Bool) : Combined need ε := by
  cases need
  · refine ⟨0,1,0,by norm_num,fun d m hm _ => ?_⟩
    let o : Fin m := ⟨0,by omega⟩
    refine ⟨fun _ => BoolMM.word false o o o,0,by simp,?_⟩
    simp only [Nat.cast_zero]
    positivity
  have hh := Weight.speed he
  obtain ⟨a,D,P,hD,fa⟩ := hh .full
  obtain ⟨b,E,Q,hE,fb⟩ := hh .half
  obtain ⟨c,F,R,hF,fc⟩ := hh .unit
  refine ⟨a+b+c,D+E+F,P+Q+R,by positivity,?_⟩
  intro d m hm hd
  rw [Nat.add_mul,Nat.add_mul] at hd
  obtain ⟨p,u,hp,hu⟩ := fa d m hm (by omega)
  obtain ⟨q,v,hq,hv⟩ := fb d m hm (by omega)
  obtain ⟨r,w,hr,hw⟩ := fc d m hm (by omega)
  refine ⟨(fun t => match t with | .full => p | .half => q | .unit => r), u+v+w,?_,?_⟩
  · rintro _ (_|_|_)
    · exact expand hp (by omega) (by intro n; rw [eval_add,eval_add];omega)
    · exact expand hr (by omega) (by intro n; rw [eval_add,eval_add];omega)
    exact expand hq (by omega) (by intro n; rw [eval_add,eval_add];omega)
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (add_le_add hu hv) hw

theorem count_size (m : ℕ) : width (count m) ≤ 5*width m^2 := by
  unfold count width; nlinarith

theorem guards :
    ∃ c : ℕ, ∃ D : ℝ, ∃ P : ℕ[X], 0 < D ∧
    ∀ d m : ℕ, c*width m ^ 2 ≤ d → ∃ (q : Choice d m) (w : ℕ),
      Fast.Avoids q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^((9:ℝ)/4) := by
  obtain ⟨c,D,P,hD,f⟩ := Fast.avoidance 7 (by norm_num : (0:ℝ)<1/8)
  refine ⟨c*5,D*5^((9:ℝ)/8),P,by positivity,?_⟩
  intro d m hd
  rw [Nat.mul_assoc] at hd
  obtain ⟨q,w,hq,hw⟩ := f d (count m) ((Nat.mul_le_mul_left c (count_size m)).trans hd)
  rw [show (1:ℝ)+1/8=9/8 by norm_num] at hw
  refine ⟨q,w,hq,hw.trans ?_⟩
  have hh : (width (count m):ℝ) ≤ 5*(width m:ℝ)^2 := by exact_mod_cast count_size m
  have hu := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 9/8)
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul (by positivity),
    show ((2:ℕ):ℝ)*(9/8) = 9/4 by norm_num] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hD.le

end Provision

end Rank2.Prime
