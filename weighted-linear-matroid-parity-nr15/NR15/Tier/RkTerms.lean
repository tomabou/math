import NR15.Tier.RjPrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast.Rates
open Upper Segments
variable {δ : ℝ} {N n R r k v j u D bands m b a : ℕ}


theorem large_log (b₀ : b ≤ 2048*N) :
    (logFactor (640*b):ℝ) ≤ 2000000*logFactor N := by
  exact_mod_cast (logFactor_scale (show 640*b ≤ 1999999*N by omega))

theorem stake_bound (e : 0 < δ) (b₀ : b ≤ 2048*N) (u₀ : u ≤ 1+2*j) (R : ℕ) :
    stake (9/4+δ) b u ≤ 2048 * bill δ N R j := by
  have v := fee_nn e
  have s : (b:ℝ) ≤ 2048*N := by exact_mod_cast b₀
  have p := power_bound e u₀
  unfold stake
  have q := mul_le_mul (mul_le_mul_of_nonneg_left s v) p (excess_nn ..) (by positivity)
  linarith only [q,term_bound e N R j]

theorem amount_bound (e : 0 < δ) (m₀ : m ≤ 64*R) (b₀ : b ≤ 2048*N)
    (u₀ : u ≤ 1+2*j) :
    unitFee (9/4+δ) * Upper.amount ((9/4+δ)-1) m b u ≤
      1000000000000 * bill δ N R j := by
  have v := fee_nn e
  have s : (b:ℝ) ≤ 2048*N := by exact_mod_cast b₀
  have r : (m:ℝ) ≤ 64*R := by exact_mod_cast m₀
  have p := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul r s (by positivity) (by positivity))
      (large_log b₀) (by positivity) (by positivity)) v
  have q := stake_bound e b₀ u₀ R
  unfold Upper.amount Upper.area
  unfold stake at q
  linarith only [p,q,area_bound e N R j,nn e N R j]

theorem linear_bound (e : 0 < δ) (m₀ : m ≤ 16*R) (b₀ : b ≤ 32*N) (small : R ≤ N)
    (j : ℕ) :
    linear (9/4+δ) m b ≤ 100000000000000 * bill δ N R j := by
  have v := fee_nn e
  have l := logs N
  have s : (b:ℝ) ≤ 32*N := by exact_mod_cast b₀
  have r : (m:ℝ) ≤ 16*R := by exact_mod_cast m₀
  have t : (logFactor m:ℝ) ≤ 17*logFactor N := by
    exact_mod_cast logFactor_scale (show m ≤ 16*N by omega)
  have g : vault (9/4+δ) b ≤ 256000000 * (unitFee (9/4+δ)+1)*logFactor N := by
    unfold vault
    linarith only [l,mul_le_mul_of_nonneg_left
      (large_log (show 64*b ≤ 2048*N by omega)) v]
  have y := mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul r s (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 16)) t
    (by positivity) (by positivity)
  unfold linear
  have q := mul_le_mul g y (by positivity) (by positivity)
  linarith only [q,fixed_bound e N R j,nn e N R j]

end NR53.Recovery.Mid.Fir.Fast.Rates
