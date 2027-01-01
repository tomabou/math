import WLMI.ThreadBits.DenseLifts
import WLMI.ThreadBits.Choices

/-! # One complete level of the dense solver -/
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

theorem proceed (H : DenseTerms C O F M S j i)
    (h : Pool F M S n J u U W) (hn : n ≤ i)
    (hd : d+1 ≤ 6) (hk : k ≤ n) (ht : n^2*u^3 ≤ (k+1)*U)
    (hs : 0 < k → Tiers.Solves (startSize n k J) J d W)
    (hp : ∀ h₀, SolvedDense C O j i ((hs h₀).program (world K))) :
    SolvedDense C O j i ((h.proceed hd hk ht hs).program (world K)) := by
  have hg : GlassReady C O j (h.gl (K:=K)) :=
    Dense.certified (Dense.glass C H.laws F h.positive h.small (by have := h.logarithm; omega))
      H.roots (H.normalize _ hn)
  dsimp only [Pool.proceed,Flag.CallBound.weaken]
  apply dCombine H.laws _ _ _ _ _ hg (capacity hn)
  · exact H.begin h hn hd hk hs hp
  · apply dClose H.laws _ _ _ _ _ _ _ _ hg (H.error _) (H.margin _) (capacity hn)
    · apply Plan.plans H.laws H.stride
      exact fun _ _ => H.fitter _ _ _ _ hn
    · exact O.dRespond (o:=world K) h hd
    · exact (H.digits h.positive hn h.logarithm hd).check
    · exact H.answer h hn hd

end DenseTerms
end WLMI.ThreadBits
