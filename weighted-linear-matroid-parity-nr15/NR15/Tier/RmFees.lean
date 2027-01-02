import NR15.Tier.RlRates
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

theorem supply (e : 0 < δ) (m₀ : m ≤ R) (j : ℕ) :
    Thaw.Fast.supplyTime δ n bands r m ≤ 110000000000000 * bill δ N R j := by
  have v := linear_bound e d.height d.width d.small j
  have z : (m:ℝ)+1 ≤ 2*R := by
    have p := d.positive
    exact_mod_cast (show m+1 ≤ 2*R by omega)
  have y := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d.axes)
    (by norm_num : (0:ℝ) ≤ 2)) z (by positivity) (by positivity)
  unfold Thaw.Fast.supplyTime
  linarith only [v,y,rectangle_bound e N R j,nn e N R j]

theorem ledger (e : 0 < δ) (m₀ : m ≤ R) (a₀ : a ≤ R) (v₀ : v ≤ R)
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
  have b := d.supply e m₀ j
  have v := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) (Nat.one_le_cast.mpr p)
  unfold Thaw.Fast.ledgerTime Thaw.charge rate
  apply max_le
  · linarith only [z,rectangle_bound e N R j,nn e N R j]
  linarith only [r₀,s₀,b,q,v,rectangle_bound e N R j,nn e N R j]

theorem expose (e : 0 < δ) (m₀ : m ≤ R) (a₀ : a ≤ R) (v₀ : v ≤ R)
    (v₁ : v ≤ j) (u₀ : u ≤ j) :
    Thaw.Fast.time δ n k r m a v D bands u ≤ rate δ N R j :=
  max_le (d.batch e _) (d.ledger e m₀ a₀ v₀ v₁ u₀)

end Sizes

end NR53.Recovery.Mid.Fir.Fast.Rates
