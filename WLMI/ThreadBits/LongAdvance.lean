import WLMI.ThreadBits.LongDigits

/-! # A step of the outer solver, conditional only on its one recursive child -/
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


theorem advance (hd : d < 100)
    (q : Long.Whole (Long.child n r u J) r u J L B D d)
    (hq : SolvedWide C O j i (q.program (world K))) :
    SolvedWide C O j i ((p.advance e A hd q).program (world K)) := by
  dsimp only [Long.Rates.advance,Split.CallBound.weaken]
  apply wCombine H.laws _ _ _ _ _ _ (H.level p e d hn)
  · dsimp only [Long.Rates.opening,Split.CutBound.weaken]
    exact O.longLift (o:=world K) p e hd e.child_le q le_rfl
  · exact O.longAdaptive (o:=world K) p e A hd
  · exact H.opening p e hn hd q hq
  · exact (H.digit p e hn e.pos le_rfl hd d).check
  · exact H.adaptive p e hn hd

end LongTerms
end WLMI.ThreadBits
