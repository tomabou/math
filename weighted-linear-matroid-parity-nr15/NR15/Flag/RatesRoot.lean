import NR15.Flag.RatesBoost
import NR15.Flag.ArcBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
open NR53.Wedge.Spin.Deferred.Nested
variable {δ : ℝ} {n d p N H M a b t T k Q j J m r q C R B : ℕ}

def ground (δ : ℝ) (N H M B d : ℕ) :=
  L N^3 * gain δ H * ((N:ℝ)*H^2*M+(N:ℝ)*B*d)

theorem ground_zero : full δ N H M 0 0 ≤ ground δ N H M B d := by
  unfold full size ground gain L
  push_cast
  simp only [add_zero,mul_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem affine_ground (dt : 0 < δ) {x c : ℝ}
    (z : x ≤ c*ground δ N H M B d) (w : c ≤ 300000000000000000) :
    x ≤ envelope δ N H M B d := by
  have a : c ≤ 300000000000000000*coeff δ := by
    linarith only [w,show 1 ≤ coeff δ from NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt]
  have g : 0 ≤ ground δ N H M B d := full_nn.trans ground_zero
  refine z.trans ((mul_le_mul_of_nonneg_right a g).trans ?_)
  rw [factor]
  exact le_of_eq (by unfold ground gain L coeff;ring)

theorem root_bound {z : ℕ} (v : z ≤ 256*(H*H)) (u : H ≤ B*B) :
    (z:ℝ)^(1/4:ℝ) ≤ 4*B := by
  have a : z ≤ (4*B)^4 := by
    calc
      _ ≤ 256*((B*B)*(B*B)) := v.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul u u))
      _ = _ := by ring
  have b : (z:ℝ) ≤ (4*(B:ℝ))^4 := by exact_mod_cast a
  convert Real.rpow_le_rpow (by positivity) b (show (0:ℝ) ≤ 1/4 by norm_num) using 1
  rw [←Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem small_power {z : ℕ} (dt : 0 < δ) (d₀ : δ ≤ 1) (v : z ≤ 256*(H*H)) :
    (z:ℝ)^δ ≤ 256*gain δ H := by
  have e := gain_lower dt H (x:=H) (by omega)
  have g : (256:ℝ)^δ ≤ 256 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 256 by norm_num) d₀
  have y := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr v) dt.le
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Nat.cast_ofNat] at y
  exact y.trans (mul_le_mul g e (by positivity) (by norm_num))

namespace Shape
variable (s : Shape N H M)
include s

theorem span_word (dt : 0 < δ) (d₀ : δ ≤ 1) (v : H ≤ B*B)
    (e : d+2*r ≤ 128*(H*H)) (u : r ≤ 2*H*M) :
    ((d+2*r+2*(64*H):ℕ):ℝ)^(5/4+δ) ≤
      135168 * gain δ H * ((H:ℝ)^2*M + B*(d:ℝ)) := by
  let z := d+2*r+2*(64*H)
  have a : z ≤ 256*(H*H) := by
    have := Nat.le_mul_of_pos_right H s.large
    unfold z
    omega
  have x : (z:ℝ)^(1/4:ℝ) ≤ 4*B := root_bound a v
  have y : (z:ℝ)^(1/4:ℝ) ≤ 4*H := root_bound a (Nat.le_mul_of_pos_right _ s.large)
  have p := small_power dt d₀ a
  have j : 2*r+2*(64*H) ≤ 132*H*M := by
    have := Nat.le_mul_of_pos_right H s.radius
    rw [Nat.mul_assoc] at u ⊢
    omega
  have k : ((2*r+2*(64*H):ℕ):ℝ) ≤ 132*(H:ℝ)*M := by exact_mod_cast j
  have q : (z:ℝ)*(z:ℝ)^(1/4:ℝ) ≤ 528*((H:ℝ)^2*M + B*(d:ℝ)) := by
    conv_lhs => lhs; unfold z;rw [Nat.add_assoc,Nat.cast_add]
    rw [add_mul]
    have f := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg d)
    have g := mul_le_mul k y (by positivity) (by positivity)
    linarith only [f,g,show (0:ℝ) ≤ B*(d:ℝ) by positivity]
  have pos : (0:ℝ) < z := Nat.cast_pos.mpr (by unfold z;have := s.large;omega)
  change (z:ℝ)^(5/4+δ) ≤ _
  rw [show (5:ℝ)/4=1+1/4 by norm_num,Real.rpow_add pos,Real.rpow_add pos,Real.rpow_one]
  exact (mul_le_mul q p (by positivity) (by positivity)).trans_eq (by ring)

end Shape

end NR15.Flag.StaticCost

