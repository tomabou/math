import WLMI.ThreadBits.NearReady

/-! # All recursive calls and return paths through the compact solver -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

variable {B : Spine.Supply}

theorem SolvedWide.larger {P : Policy} {g : Flag.Range} {t' b' c' : ℕ}
    {p : Split.CallBound n r (samples J) P g t b c}
    (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c')
    (hp : SolvedWide C O j i (p.program (world K))) :
    SolvedWide C O j i ((p.weaken ht hb hc).program (world K)) := hp

theorem Wide.larger {P : Policy} {g : Flag.Range} {t' b' c' : ℕ}
    {p : Split.CallBound n r (samples J) P g t b c}
    (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c')
    (hp : Wide C O j (p.program (world K))) :
    Wide C O j ((p.weaken ht hb hc).program (world K)) := hp

namespace NearTerms
variable (H : NearTerms C O F B M S j i) (h : Skin.Local.Size n r u J) (hn : n ≤ i)
include H hn

theorem run :
    SolvedWide C O j i ((Skin.Local.run F B M S h).program (world K)) := by
  unfold Skin.Local.run
  apply SolvedWide.larger
  apply wCombine H.laws _ _ _ _ _ _ (H.kit h hn _ _ _)
  · dsimp only [Skin.Local.open_child,Split.CutBound.weaken]
    apply O.localLift (o:=world K)
  · exact O.localAdaptive (o:=world K) h
  · exact H.first h hn
  · apply Wide.larger
    exact (H.compactDigits h hn h.length le_rfl (by decide : 4 ≤ 6)).check
  · exact H.adaptive h hn

end NearTerms
end WLMI.ThreadBits
