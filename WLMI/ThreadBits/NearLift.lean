import WLMI.ThreadBits.NearTerms

/-! # Lifting the dense child or the selected digit call -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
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

theorem lift {w : Flag.Range} (hs : s ≤ n)
    (p : Split.CallBound s r (samples J) (policy J d) w a b c) (hd : d < 4)
    (hb : b ≤ Tiers.risk J 3) (hp : SolvedWide C O j i (p.program (world K))) :
    SendWide C O j ((Skin.Local.lift F h hs p hd hb).program (world K)) := by
  dsimp only [Skin.Local.lift,Split.CutBound.weaken]
  apply wCompiled H.laws H.roots
  · exact Wide.nearReturning C H.laws F h.pos n
  · intro u v he
    subst n
    exact fun _ => C.free rfl
  · exact H.down _ hn
  · exact H.toDenseTerms.shift _
  · exact H.toDenseTerms.error _
  · exact hp

theorem adaptive :
    SendWide C O j ((Skin.Local.adaptive F B M S h).program (world K)) := by
  dsimp only [Skin.Local.adaptive]
  apply wAdaptive
  intro s hp hs
  dsimp only [Split.CutBound.weaken]
  apply H.lift h hn
  exact H.compactDigits h hn hp hs _

theorem first :
    SendWide C O j ((Skin.Local.open_child F B M S h).program (world K)) := by
  dsimp only [Skin.Local.open_child,Split.CutBound.weaken]
  apply H.lift h hn
  exact H.child h hn

end NearTerms
end WLMI.ThreadBits
