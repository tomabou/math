import WLMI.ThreadBits.RapidFinish
import WLMI.ThreadBits.PanelPart

/-! # The paired dictionary probes before the adaptive search -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored Values)

theorem factor (L : Laws C) {z : Box K r n k l} (hz : Joint C.g (Stored z) b) :
    C.safe b (tree (Half.factorCode (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (Pending.handle C z) := by
  apply C.pair
  · apply C.table; intro i
    exact C.seq (C.pair (C.free rfl) (Pending.slice L hz i)) (C.free rfl)
  · apply C.table; intro e
    exact C.seq (C.pair (C.free rfl) (Pending.Rquery hz e).check) (C.free rfl)

theorem setup (L : Laws C) (hr : 0 < r) (hn : r ≤ n)
    (x : Rapid.Input K r n N l) (hm : Mirror C J)
    (ha : Joint C.g (Stored x.2.1.A.1) b) (hb : Joint C.g (Stored x.2.1.B.1) b) :
    C.safe b (tree (Rapid.setupCode (K:=K) (N:=N) (l:=l) hr hn).program)
      ((input hm).repr x) := by
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.seq (C.free rfl)
  apply C.pair
  · apply C.seq (C.free rfl)
    threadOut C
    exact factor L ha
  · apply C.seq (C.free rfl)
    threadOut C
    exact factor L hb

end WLMI.ThreadBits.RapidChecks
end
