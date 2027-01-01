import WLMI.ThreadBits.LongAdvance
import WLMI.ThreadBits.NearRun

/-! # Induction through the actual shrinking recurrence of the long solver -/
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


theorem compact (ho : Skin.Local.close n r) (d : ℕ) :
    SolvedWide C O j i ((p.compact e ho d D).program (world K)) := by
  dsimp only [Long.Rates.compact,Split.CallBound.weaken,Long.relax]
  exact H.toNearTerms.run _ hn

theorem solve (hd : d ≤ 100) (hs : n ≤ r*u^d) :
    SolvedWide C O j i ((p.solve e A hd hs).program (world K)) := by
  induction d generalizing n with
  | zero =>
    dsimp only [Long.Rates.solve,Nat.recAux]
    exact H.compact p e hn _ _
  | succ d ih =>
    dsimp only [Long.Rates.solve,Nat.recAux]
    split
    · exact H.compact p e hn _ _
    · apply H.advance p e hn hd
      apply ih
      exact e.child_le.trans hn

end LongTerms
end WLMI.ThreadBits
