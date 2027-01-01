import WLMI.ThreadBits.NearTerms

/-! # The additional interfaces at a large aspect ratio -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace WLMI.ThreadBits
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J L j k g D m i s d v U W B : ℕ}
    {O : Origin K (samples L) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}
    {Z : Spine.Supply}

structure LongTerms (C : Machine K) (O : Origin K (samples L) r)
    (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (D j i : ℕ) (A : Menu.Stock (samples L) L (L^D))
    : Prop extends NearTerms C O F Z M S j i where
  far : ∀ {n u J B d} (p : Long.Rates F Z M S L B) (e : Long.Region n r u J L)
    (ho : ¬ Skin.Local.close n r) (hd : d ≤ 100)
    (v : ℕ), n ≤ i → SolvedWide C O j i ((p.far e A ho hd v).program (world K))
  level : ∀ {n u J B} (p : Long.Rates F Z M S L B) (e : Long.Region n r u J L)
    (d : ℕ), n ≤ i → Equipped C O j i (p.tools e d)

namespace LongTerms

variable {A : Menu.Stock (samples L) L (L^D)}
variable (H : LongTerms C O F Z M S D j i A) (p : Long.Rates F Z M S L B)
    (e : Long.Region n r u J L) (hn : n ≤ i)
include H hn

theorem lift {w : Flag.Range} (hd : d < 100) (hs : s ≤ n)
    (q : Split.CallBound s r (samples L) (Long.plan J L d) w a b c)
    (hb : b ≤ Long.risk J L d) (hq : SolvedWide C O j i (q.program (world K))) :
    SendWide C O j ((p.lift e hd hs q hb).program (world K)) := by
  dsimp only [Long.Rates.lift,Split.CutBound.weaken]
  apply wCompiled H.laws H.roots
  · intro a b he; together []
  · exact Wide.nearReturning C H.laws F e.hr n
  · exact fun he => farLookup C he
  · exact H.down _ hn
  · have he := H.stride
    have ht := e.high
    unfold Tiers.stride at he
    simp only [Long.shift,Long.plan]
    omega
  · exact H.toNearTerms.toDenseTerms.error 0
  · exact hq

end LongTerms
end WLMI.ThreadBits
