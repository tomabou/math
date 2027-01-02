import NR15.Flag.RatesEnvelope
import NR15.Tier.RmFees
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast.Rates
open Upper Segments
variable {δ : ℝ} {N n R r k v j u D bands m b a : ℕ}


namespace Sizes
open Wedge.Spin.Deferred Wedge.Spin.Deferred.Thaw Wedge.Spin.Deferred.Thaw.Fast

variable (d : Sizes N R n k r D bands)
include d

theorem supply10 (e : 0 < δ) (m₀ : m ≤ 10*R) (j : ℕ) :
    Thaw.Fast.supplyTime δ n bands r m ≤ 110000000000000 * bill δ N R j := by
  have v := linear_bound e d.height d.width d.small j
  have z : (m:ℝ)+1 ≤ 11*R := by
    have p := d.positive
    exact_mod_cast (show m+1 ≤ 11*R by omega)
  have y := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d.axes)
    (by norm_num : (0:ℝ) ≤ 2)) z (by positivity) (by positivity)
  unfold Thaw.Fast.supplyTime
  linarith only [v,y,rectangle_bound e N R j,nn e N R j]

theorem ledger10 (e : 0 < δ) (m₀ : m ≤ 10*R) (a₀ : a ≤ R) (v₀ : v ≤ R)
    (v₁ : v ≤ j) (u₀ : u ≤ j) :
    Thaw.Fast.ledgerTime δ n bands r m a v u ≤ rate δ N R j := by
  have p := d.positive
  have s := d.small
  have l := d.axes
  have q : (n:ℝ)+1 ≤ 2*N := by exact_mod_cast (show n+1 ≤ 2*N by omega)
  have y : (a:ℝ)+1 ≤ 2*R := by exact_mod_cast (show a+1 ≤ 2*R by omega)
  have z := mul_le_mul q y (by positivity) (by positivity)
  have h := d.width
  have w : Thaw.Fast.online n bands ≤ 2048*N := by
    unfold Thaw.Fast.online
    omega
  have r₀ := amount_bound e (show a+2*v+1 ≤ 64*R by omega) (show 3*n+1 ≤ 2048*N by omega)
    (show v ≤ 1+2*j by omega)
  have s₀ := stake_bound e w (show u ≤ 1+2*j by omega) R
  have b := d.supply10 e m₀ j
  have v := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) (Nat.one_le_cast.mpr p)
  unfold Thaw.Fast.ledgerTime Thaw.charge rate
  apply max_le
  · linarith only [z,rectangle_bound e N R j,nn e N R j]
  linarith only [r₀,s₀,b,q,v,rectangle_bound e N R j,nn e N R j]

theorem expose10 (e : 0 < δ) (m₀ : m ≤ 10*R) (a₀ : a ≤ R) (v₀ : v ≤ R)
    (v₁ : v ≤ j) (u₀ : u ≤ j) :
    Thaw.Fast.time δ n k r m a v D bands u ≤ rate δ N R j :=
  max_le (d.batch e _) (d.ledger10 e m₀ a₀ v₀ v₁ u₀)

end Sizes

end NR53.Recovery.Mid.Fir.Fast.Rates


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B K slots lit steps r v D bands j : ℕ}

open NR53.Wedge.Spin.Deferred

theorem Shape.envelope_thaw (s : Shape N H M) (dt : 0 < δ)
    (w : n ≤ N) (x : slots ≤ N) (y : lit ≤ H*H) (z : steps ≤ 10*(H*H))
    (g : r ≤ H*H) (u : v ≤ H*H) (q : D ≤ N) (c : bands ≤ 4*lit+2)
    (e : j ≤ k) (m : k ≤ 36*(H*H)) (size : H ≤ B*B) :
    Thaw.Fast.time δ n slots lit steps r v D bands j ≤ envelope δ N H M B (k+v) := by
  have l : NR53.Recovery.Mid.Fir.Fast.Rates.Sizes N (H*H) n slots lit D bands :=
    ⟨Nat.mul_pos s.large s.large,s.room,w,x,y,q,c⟩
  have p : max v k ≤ 36*(H*H) := max_le (u.trans (by omega)) m
  exact (l.expose10 dt z g u (le_max_left v k) (e.trans (le_max_right v k))).trans
    ((s.envelope_rate dt size p).trans (envelope_mono dt le_rfl le_rfl (by omega)))

end NR15.Flag.StaticCost
