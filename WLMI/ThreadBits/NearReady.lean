import WLMI.ThreadBits.NearLift

/-! # All recursive calls and return paths through the compact solver -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

variable {B : Spine.Supply}

namespace NearTerms
variable (H : NearTerms C O F B M S j i) (h : Skin.Local.Size n r u J) (hn : n ≤ i)
include H hn

theorem kit (hk : k ≤ n) (b d : ℕ) :
    Equipped C O j i (Skin.Local.equipment F h hk (samples J) b d) := by
  let T := fun o : Twin.World =>
    Skin.Local.product (K:=o.El) F h.length h.pos h.width (h.big.trans h.width)
  have ht : coherent% (fun o : Twin.World => Skin.Local.product (K:=o.El) F h.length h.pos h.width (h.big.trans h.width)) := by together []
  have hu : GlassReady C O j (Skin.Local.regular F h.length h.width
      (show n ≤ 2^J by have := h.log; omega)) :=
    Dense.certified (Dense.regular C H.laws F h.length h.width (by have := h.log; omega))
      H.roots (H.normalize _ hn)
  unfold Skin.Local.equipment
  apply Materialize.ready T ht _ _ _ _ _ (H.initial h hn h.length le_rfl) hu H.roots H.one
    (capacity hn) (H.toDenseTerms.error _) (H.toDenseTerms.margin _)
  · exact H.fitter _ _ _ _ hn
  · apply Plan.plans H.laws H.stride
    exact fun _ _ => H.fitter _ _ _ _ hn

end NearTerms
end WLMI.ThreadBits
