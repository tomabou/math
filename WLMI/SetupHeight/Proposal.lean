import WLMI.SetupHeight.Review

/-! # Reading labels and prices from the returned proposal -/
noncomputable section
set_option maxRecDepth 8192
namespace WLMI.Setup
open Twin History BodyHeight PivotBits.TraceCheck

theorem fold_plain {n : ℕ} {a b : Twin.Tree}
    (ha : PivotBits.TraceCheck.plain a = true) (hb : PivotBits.TraceCheck.plain b = true) :
    PivotBits.TraceCheck.plain (.fold n a b) = true := by
  rw [PivotBits.TraceCheck.plain,ha,hb]; rfl

theorem branch_plain {a b c : Twin.Tree} (ha : PivotBits.TraceCheck.plain a = true)
    (hb : PivotBits.TraceCheck.plain b = true) (hc : PivotBits.TraceCheck.plain c = true) :
    PivotBits.TraceCheck.plain (.branch a b c) = true := by
  rw [PivotBits.TraceCheck.plain,ha,hb,hc]; rfl

theorem pack_plain {n : ℕ} (m r : ℕ) (d : Fin n) :
    PivotBits.TraceCheck.plain (tree (Normalize.packCode (K:=ℚ) (m:=m) (r:=r) d).program) =
      true := by
  apply cat
  · apply fold_plain
    · rfl
    · apply branch_plain
      · rfl
      · apply PivotBits.TraceCheck.choose
        · rfl
        · rfl
        · apply fork
          · rfl
          · apply rep_plain <;> rfl
      · rfl
  · rfl

theorem decode_plain {n : ℕ} (d : Fin n) (r : ℕ) :
    PivotBits.TraceCheck.plain (tree (Skin.decodeCode (K:=ℚ) d r).program) = true := by
  apply cat
  · apply fork
    · rfl
    · apply cat
      · rfl
      · exact pack_plain _ _ d
  · rfl

end WLMI.Setup
