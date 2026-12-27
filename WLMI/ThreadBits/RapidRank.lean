import WLMI.ThreadBits.SurveyRank
import WLMI.ThreadBits.RapidFinish

/-! # Natural products by the literal two in rebuilding the dense phase -/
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

open WLMI.PivotBits.TraceCheck (plain cat fork)
open Scanning

theorem offset (L : Laws C) (hj : 1 ≤ j) (n r : ℕ) (x : History.V) :
    C.safe j (tree (Layer.offsetCode (K:=K) (r:=r) n).program) x := by
  apply C.seq _ (C.free rfl)
  exact C.pair (C.free rfl) (Scanning.twice (X:=Layer.RankIn r) L hj rfl _)

theorem row (L : Laws C) (hj : 1 ≤ j) (n r : ℕ) (x : History.V) :
    C.safe j (tree (Layer.rowCode (K:=K) (r:=r) n).program) x := by
  apply C.table; intro i
  apply C.seq _ (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (offset L hj n r _)) (C.free rfl)

theorem column (L : Laws C) (hj : 1 ≤ j) (n r : ℕ) (x : History.V) :
    C.safe j (tree (Layer.columnCode (K:=K) (n:=n) (r:=r)).program) x := by
  apply C.table; intro i
  exact C.branch (C.free rfl) (C.seq (C.free rfl) (offset L hj n r _)) (C.free rfl)

theorem reset (L : Laws C) (hj : 1 ≤ j) (n r : ℕ) (x : History.V) :
    C.safe j (tree (Layer.resetCode (K:=K) (n:=n) (r:=r)).program) x := by
  apply C.seq (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (row L hj n r _))
    (C.pair (C.seq (C.free rfl) (row L hj n r _)) (C.seq (C.free rfl) (column L hj n r _)))

theorem rebuild (L : Laws C) (hj : 1 ≤ j) (n r : ℕ) (x : History.V) :
    C.safe j (tree (Rapid.rebuildCode (K:=K) (n:=n) (r:=r)).program) x :=
  C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (reset L hj n r _))) (C.free rfl)

end WLMI.ThreadBits.RapidChecks
end
