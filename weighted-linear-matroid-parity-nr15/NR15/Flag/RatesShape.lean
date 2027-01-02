import NR15.Flag.RatesBudget
import NR15.Flag.MZRotate
import NR15.Flag.MacroReady
import NR15.Root.MdTray
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


def cap (δ : ℝ) (N H M k Q : ℕ) :=
  100000000000 * ((logFactor (36*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ) *
    ((N:ℝ)*H*H*M + (N:ℝ)*H*((k:ℝ)+Q))

def size (N H M k Q : ℕ) := (N:ℝ)*H^2*M + (N:ℝ)*H*((k:ℝ)+Q)
def full (δ : ℝ) (N H M k Q : ℕ) := L N^3 * gain δ H * size N H M k Q

structure Shape (N H M : ℕ) : Prop where
  large : 1 ≤ H
  room : H*H ≤ N
  radius : 1 ≤ M

theorem from_rail (a : Rail.Scale n d p N H M b t T) : Shape N H M :=
  ⟨le_trans (by norm_num) a.large, by have := a.wide; omega,a.positive⟩

theorem from_macro (c : Macro.Scale n d p N H M a b t) : Shape N H M :=
  ⟨by have := c.base; omega,by have := c.wide;omega,c.positive⟩

theorem cap_mono {m j q : ℕ} (w : m ≤ M) (g : j ≤ k) (h : q ≤ Q) :
    cap δ N H m j q ≤ cap δ N H M k Q := by
  unfold cap
  gcongr

theorem full_nn : 0 ≤ full δ N H M k Q := by unfold full L gain size; positivity

theorem allot {X C : ℝ} (e : X ≤ C*full δ N H M k Q) (g : C ≤ 100000000000) :
    X ≤ cap δ N H M k Q := by
  have r := e.trans (mul_le_mul_of_nonneg_right g full_nn)
  unfold full size gain L at r
  unfold cap
  convert r using 1
  ring

theorem main : (N:ℝ)*H^2*M ≤ size N H M k Q := le_add_of_nonneg_right (by positivity)
theorem event : (N:ℝ)*H*k ≤ size N H M k Q :=
  (mul_le_mul_of_nonneg_left (by simp) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))
theorem fee : (N:ℝ)*H*Q ≤ size N H M k Q :=
  (mul_le_mul_of_nonneg_left (by simp) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem expand (dt : 0 < δ) :
    size N H M k Q ≤ full δ N H M k Q :=
  le_mul_of_one_le_left (by unfold size; positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (rich _)) (gain_one dt _))

theorem reduce (dt : 0 < δ) : L N * gain δ H * size N H M k Q ≤ full δ N H M k Q := by
  unfold full
  have h := rich N
  have v := gain_one dt H
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ h (by norm_num)) (by linarith))
    (by unfold size; positivity)

namespace Shape
variable (s : Shape N H M)
include s

theorem plan : Ledger.Plan 0 0 N H 1 0 0 0 := by
  have hz := s.large
  have hr := s.room
  have hv : 1 ≤ (H:ℝ) := by exact_mod_cast hz
  refine ⟨?_,?_,hv,?_,by simp,hz,by simp,by simp,by simp,by simp⟩
  · have a : 1 ≤ H*H := Nat.mul_pos hz hz
    simpa using (show 1 ≤ (N:ℝ) by exact_mod_cast a.trans hr)
  · simpa using one_le_pow₀ hv (n:=2)
  rw [sq]; exact_mod_cast hr

theorem base : (N:ℝ)*H^2 ≤ size N H M k Q :=
  (le_mul_of_one_le_right (by positivity) (show 1 ≤ (M:ℝ) by exact_mod_cast s.radius)).trans main

theorem covered (dt : 0 < δ) :
    Ledger.core N H 1 0 0 0 0 ≤ full δ N H M k Q := by
  refine (Ledger.full_core dt).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold L gain; positivity)
  simpa [Ledger.size] using s.base (k:=k) (Q:=Q)

theorem setup (dt : 0 < δ) :
    Refit.setup N H ≤ 8*full δ N H M k Q :=
  s.plan.provision.trans (mul_le_mul_of_nonneg_left (s.covered dt) (by norm_num))

theorem release (dt : 0 < δ) :
    Release.time N H ≤ 300000*full δ N H M k Q :=
  s.plan.charge.trans (mul_le_mul_of_nonneg_left (s.covered dt) (by norm_num))

theorem series (dt : 0 < δ) :
    (N:ℝ)*H^2*L N ≤ full δ N H M k Q :=
  s.plan.series.trans (s.covered dt)

theorem pay_N (dt : 0 < δ) : (N:ℝ) ≤ full δ N H M k Q :=
  s.plan.N_size.trans (Ledger.core_le.trans (s.covered dt))

theorem enough (dt : 0 < δ) : 1 ≤ cap δ N H M k Q := by
  apply allot (C:=1) _ (by norm_num)
  rw [one_mul]
  exact s.plan.N_one.trans (s.pay_N dt)
end Shape
end NR15.Flag.StaticCost
