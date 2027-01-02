import NR15.Flag.RatesScaled
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B K J R U : ℕ}

def envelope (δ : ℝ) (N H M B k : ℕ) :=
  3000000 * coeff δ * linear δ N H M B k

theorem factor :
    envelope δ N H M B k =
    300000000000000000 * NR53.Recovery.Mid.Fir.Fast.Rates.coefficient δ *
      ((logFactor (36*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ) *
      ((N:ℝ)*H*H*M+(N:ℝ)*B*k) := by
  unfold envelope linear coeff
  ring

theorem normal (dt : 0 < δ) :
    3 * linear δ N H M B k ≤ envelope δ N H M B k := by
  unfold envelope
  apply mul_le_mul_of_nonneg_right _ (by unfold linear; positivity)
  linarith only [show 1 ≤ coeff δ from NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt]

theorem envelope_nonneg (dt : 0 < δ) : 0 ≤ envelope δ N H M B k :=
  le_trans (by unfold linear; positivity) (normal dt)

theorem envelope_mono (dt : 0 < δ) (m : M ≤ R) (g : B ≤ U) (h : k ≤ K) :
    envelope δ N H M B k ≤ envelope δ N H R U K := by
  have u : 0 ≤ coeff δ :=
    zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt)
  unfold envelope linear
  gcongr

namespace Shape
variable (s : Shape N H M)
include s

theorem envelope_cap (dt : 0 < δ) (g : k ≤ quot H B K) (h : Q ≤ quot H B J) :
    cap δ N H M k Q ≤ envelope δ N H M B (K+J) :=
  (cap_mono le_rfl g h).trans (s.quotients.trans (normal dt))

theorem envelope_base (dt : 0 < δ) :
    cap δ N H M 0 0 ≤ envelope δ N H M B k := by
  simpa only [Nat.zero_add] using
    s.envelope_cap dt (Nat.zero_le (quot H B 0)) (Nat.zero_le (quot H B k))

theorem envelope_macro (dt : 0 < δ) (g : Q ≤ quot H B K) :
    Macro.charge δ N H M Q ≤ envelope δ N H M B K := by
  have u := s.envelope_cap dt (Nat.zero_le (quot H B 0)) g
  rw [Nat.zero_add] at u
  exact (s.bounds dt).«macro».trans u

theorem envelope_pivot (dt : 0 < δ) (h : 4*a+14 ≤ B) (m : H ≤ B*M) (g : Q ≤ quot H B K) :
    Pivot.price δ N H a M Q k ≤ envelope δ N H M B (k+K) :=
  (s.pivot_scaled dt h m).trans (s.envelope_cap dt le_rfl g)

theorem envelope_trial (dt : 0 < δ) (v : H ≤ B*B) (h : k ≤ 36*(H*H)) :
    Pivot.fee δ N H M k ≤ envelope δ N H M B k := by
  have u := s.allocations (k:=k) (K:=0) (B:=B) dt
  rw [Nat.add_zero] at u
  exact (s.trial_scaled dt v h).trans u

theorem envelope_rate (dt : 0 < δ) (v : H ≤ B*B) (h : k ≤ 36*(H*H)) :
    NR53.Recovery.Mid.Fir.Fast.Rates.rate δ N (H*H) k ≤ envelope δ N H M B k :=
  (le_max_right _ _).trans (s.envelope_trial dt v h)

theorem envelope_rail (dt : 0 < δ) :
    Rail.charge δ N H M ≤ envelope δ N H M B k :=
  (s.bounds dt).rail.trans (s.envelope_base dt)

theorem envelope_tax (dt : 0 < δ) (g : b ≤ B) :
    tax δ N H R b k (quot H b K) (quot H b k) ≤ envelope δ N H (M+R*R) B (k+K) := by
  have q (j : ℕ) : (H:ℝ)*quot H b j ≤ (B:ℝ)*j+H := by
    exact_mod_cast (ceiling (B:=b) (H:=H) (K:=j)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right j g) H)
  have h : (H:ℝ) ≤ (H:ℝ)*H*M := by
    exact_mod_cast (Nat.le_mul_of_pos_right H s.large).trans (Nat.le_mul_of_pos_right _ s.radius)
  have p : (b:ℝ)*k ≤ (B:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_right k g
  apply le_trans _ (normal dt)
  unfold tax linear
  rw [mul_left_comm 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  have a : (H:ℝ)*H*R*R + (b:ℝ)*k + (H:ℝ)*(quot H b K+(quot H b k:ℝ)) ≤
      3*((H:ℝ)*H*(M+(R:ℝ)*R)+(B:ℝ)*((k:ℝ)+K)) := by
    linarith only [q K,q k,p,h,(show 0 ≤ (H:ℝ)*H*R*R by positivity),
      (show 0 ≤ (H:ℝ)*H*M by positivity),(show 0 ≤ (B:ℝ)*k by positivity),
      (show 0 ≤ (B:ℝ)*K by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) N)]

theorem envelope_restore (dt : 0 < δ) (g : b ≤ B) :
    max (Pivot.budget δ N H M) (tax δ N H R b k (quot H b K) (quot H b k))
      ≤ envelope δ N H (M+R*R) B (k+K) :=
  max_le ((s.bounds dt).budget.trans ((s.envelope_base (B:=B) (k:=k+K) dt).trans
    (envelope_mono dt (Nat.le_add_right _ _) le_rfl le_rfl))) (s.envelope_tax dt g)

end Shape
end NR15.Flag.StaticCost
