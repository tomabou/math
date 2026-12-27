import WLMI.ThreadBits.DenseProceed

/-! # All three actual levels of the paired-instance compiler -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

namespace DenseTerms

variable (H : DenseTerms C O F M S j i)
    (h : Pool F M S n J u (units J u) W) (hn : n ≤ i)
include H hn

theorem bottom (hr : n ≤ u^6*Ball.quota J*Ball.quota J) :
    SolvedDense C O j i ((h.bottom hr).program (world K)) := by
  dsimp only [Pool.bottom]
  apply H.proceed h hn
  intro he
  omega

theorem mid (hr : n ≤ u^8*Ball.quota J) :
    SolvedDense C O j i ((h.mid hr).program (world K)) := by
  dsimp only [Pool.mid,Pool.climb]
  apply H.proceed h.upgrade hn
  intro he
  apply H.bottom
  exact (min_le_left ..).trans hn

theorem top : SolvedDense C O j i (h.top.program (world K)) := by
  dsimp only [Pool.top,Pool.climb]
  apply H.proceed h.upgrade.upgrade hn
  intro he
  apply H.mid
  exact (min_le_left ..).trans hn


theorem paired (hp : 0 < n) (hu : n ≤ u^10) (hj : n+n+n ≤ 2^J) :
    SolvedDense C O j i ((Tiers.paired F M S hp hu hj).program (world K)) := by
  dsimp only [Tiers.paired,Flag.CallBound.weaken]
  apply H.top _ hn

end DenseTerms
end WLMI.ThreadBits
