import WLMI.ThreadBits.LongTerms

/-! # The two aspect-ratio cases for every selected subproblem -/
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
namespace LongTerms

variable {A : Menu.Stock (samples L) L (L^D)}
variable (H : LongTerms C O F Z M S D j i A) (p : Long.Rates F Z M S L B)
    (e : Long.Region n r u J L) (hn : n ≤ i)
include H hn


theorem digit (hs : 0 < s) (he : s ≤ n) (hd : d ≤ 100) (v : ℕ) :
    SolvedWide C O j i ((p.digit e A hs he hd v).program (world K)) := by
  dsimp only [Long.Rates.digit]
  split
  · dsimp only [Split.CallBound.weaken]
    exact H.far _ _ _ _ _ (he.trans hn)
  · dsimp only [Long.relax,Split.CallBound.weaken]
    apply H.toNearTerms.compactDigits
    exact (max_le he e.big).trans hn

theorem adaptive (hd : d < 100) :
    SendWide C O j ((p.adaptive e A hd).program (world K)) := by
  dsimp only [Long.Rates.adaptive]
  apply wAdaptive
  intro s hp hs
  dsimp only [Split.CutBound.weaken]
  apply H.lift p e hn
  exact H.digit p e hn hp hs hd.le d

theorem opening (hd : d < 100)
    (q : Long.Whole (Long.child n r u J) r u J L B D d)
    (hq : SolvedWide C O j i (q.program (world K))) :
    SendWide C O j ((p.opening e hd q).program (world K)) := by
  dsimp only [Long.Rates.opening,Split.CutBound.weaken]
  apply H.lift p e hn
  exact hq

end LongTerms
end WLMI.ThreadBits
