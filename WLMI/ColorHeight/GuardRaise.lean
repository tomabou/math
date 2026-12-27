import WLMI.ColorHeight.GuardTransform
import WLMI.ColorHeight.DigitShared

/-! # Real and matrix instructions of the stage-raising code -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Normal
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Layer
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {r n k : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem begin_check (L : Laws C) (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (v : Config K r n) (z : Wt n) (h : UnitColumns (Matrix.of v.tab.2.1)) :
    C.safe (fee C F r) (tree (beginCode (Layer.method (K:=K) F hr hn)).program)
      (.prod ((grid n).repr z) ((cfg C r n).repr v)) := by
  apply C.seq _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply Runs.use _ _ (method L F hr hn (Matrix.of v.tab.2.1) (complement z v.2) h)
  apply Runs.pair
  · exact ((((Inverse.right C _ _).seq (Inverse.left C _ _)).seq (Inverse.left C _ _)).seq
      (Inverse.right C _ _)).seq (Inverse.left C _ _)
  · apply Runs.seq (y:=.prod ((grid n).repr (K:=ℚ) z) ((grid n).repr v.2))
    · exact Runs.pair (Inverse.left C _ _) ((Inverse.right C _ _).seq (Inverse.right C _ _))
    · exact ⟨C.free rfl,C.repr (p:=remainderCode)
        (Twin.Proofs.WLMI.Layer.remainderCode C.link) (z,v.2)⟩

theorem raise (L : Laws C) (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (x : Stage K r n) (h : UnitColumns (Matrix.of x.2.2.tab.2.1)) :
    C.safe (fee C F r) (tree (raisedCode (Layer.method (K:=K) F hr hn)).program)
      ((stage C r n).repr x) := by
  let z := newWeights x.1 x.2.1
  apply Runs.use (.prod ((stage C r n).repr (K:=ℚ) x) ((prices n).repr z))
  · apply Runs.pair (Inverse.copy C _)
    apply Runs.seq (y:=.prod (.real x.1) ((prices n).repr (K:=ℚ) x.2.1))
    · exact Runs.pair (Inverse.left C _ _) ((Inverse.right C _ _).seq (Inverse.left C _ _))
    · exact ⟨C.free rfl,C.repr (p:=weightsCode)
        (Twin.Proofs.WLMI.Layer.weightsCode C.link) (x.1,x.2.1)⟩
  · apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply Runs.use _ _ (begin_check L F hr hn x.2.2 z.1 h)
    exact Runs.pair ((Inverse.right C _ _).seq (Inverse.left C _ _))
      (((Inverse.left C _ _).seq (Inverse.right C _ _)).seq (Inverse.right C _ _))

end WLMI.ThreadBits.Digits.Normal
