import WLMI.ThreadBits.Initial
import WLMI.ThreadBits.SurveyRank

/-! # Price restoration after half-panel renewal -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}


theorem patchOne : plain (tree (Portal.patchOne (K:=K) (n:=n)).program) := by
  apply PivotBits.TraceCheck.choose rfl rfl
  rw [Start.uncast]
  · rfl
  · funext z; simp only [min_def]

theorem patch (G : Three.Gear n N h k) :
    plain (tree (Portal.patchCode (K:=K) G).program) :=
  cat (fork (cat rfl (clean.linear (Orders.scatter
    (Buffers.balanced h (by have := G.pos; omega) (by have := G.height; omega))))) rfl) patchOne

theorem refresh (L : Laws C) (G : Three.Gear n N h k) (hj : 1 ≤ j) (x : History.V) :
    C.safe j (tree (Portal.refreshCode (K:=K) G).program) x := by
  have hh := G.height
  have hn := G.pos
  have h' : n ≤ 2^h := by omega
  apply C.seq (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (row L hj hn h' _ _)) (C.pair
    (C.seq (C.free rfl) (row L hj hn h' _ _)) (C.seq (C.free rfl)
      (column L hj hn h' (by omega : 0 < n+n) (by omega) _)))

theorem restore (L : Laws C) (G : Three.Gear n N h k) (hj : 1 ≤ j) (x : History.V) :
    C.safe j (tree (Portal.restoreCode (K:=K) (d:=d) G).program) x :=
  C.seq (C.free (fork rfl (fork rfl (cat rfl (patch G))))) (refresh L G hj _)

end WLMI.ThreadBits.Scanning
