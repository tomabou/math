import NR15.Flag.RatesRoot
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

def breadth (H M B d : ℕ) := 64*H*M + quot H B d

namespace Shape
variable (s : Shape N H M)
include s

theorem enough_panel (v : H ≤ B*M) (e : d+2*r ≤ 128*(H*H)) (u : r ≤ 2*H*M) :
    Panel.Limits (64*H) (d+2*r) (breadth H M B d) := by
  have a := s.large
  have c : 64*H ≤ 64*H*M := Nat.le_mul_of_pos_right _ s.radius
  have p : d ≤ M * quot H B d := by
    apply Nat.le_of_mul_le_mul_left _ a
    calc
      _ ≤ (B*M)*d := Nat.mul_le_mul_right _ v
      _ = M*(B*d) := by ring
      _ ≤ M*(H*quot H B d) := Nat.mul_le_mul_left _ (quota a)
      _ = _ := by ring
  have z : 64*H*(2*r) ≤ (64*H*M)*(64*H*M) := by
    have w : 2*r ≤ 64*H*M := by nlinarith
    exact Nat.mul_le_mul c w
  unfold breadth
  refine ⟨by omega,e.trans (by nlinarith),by omega,?_⟩
  have f := Nat.mul_le_mul_left (64*H) p
  nlinarith

theorem envelope_panel (dt : 0 < δ) (d₀ : δ ≤ 1) :
    Panel.fee δ (64*H) (breadth H M B d) (4096*N) ≤ envelope δ N H M B d := by
  have a : H ≤ H*H*M := (Nat.le_mul_of_pos_right _ s.large).trans
    (Nat.le_mul_of_pos_right _ s.radius)
  have l : H*breadth H M B d ≤ 65*(H*H*M) + B*d := by
    rw [breadth,Nat.mul_add,show H*(64*H*M)=64*(H*H*M) by ring]
    have := ceiling (H:=H) (B:=B) (K:=d)
    omega
  have c : (H:ℝ)*breadth H M B d ≤ 65*((H:ℝ)*H*M) + B*(d:ℝ) := by exact_mod_cast l
  have k : ((64*H:ℕ):ℝ)^δ ≤ 64*gain δ H := by
    have e : (64:ℝ)^δ ≤ 64 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 64 by norm_num) d₀
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul e (s.h_gain dt) (by positivity) (by norm_num)
  have w : (N:ℝ)*(H*breadth H M B d:ℝ) ≤
      65*((N:ℝ)*H^2*M+(N:ℝ)*B*d) := by
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg N),
      show (0:ℝ) ≤ N*(B:ℝ)*d by positivity]
  have y := mul_le_mul w k (by positivity) (by positivity)
  have t : gain δ H * ((N:ℝ)*H^2*M+(N:ℝ)*B*d) ≤ ground δ N H M B d :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by unfold gain;positivity)
      (one_le_pow₀ (rich _))) (by positivity)
  apply affine_ground dt (c:=64*4096*65*64) _ (by norm_num)
  calc
    _ = 64*4096 * ((N:ℝ)*(H*breadth H M B d:ℝ)*((64*H:ℕ):ℝ)^δ) :=
      by unfold Panel.fee;push_cast;ring
    _ ≤ _ := by linarith only [y,t]

end Shape

end NR15.Flag.StaticCost

