import WLMI.ThreadBits.SurveyOrder
import WLMI.ThreadBits.SurveyClean
import WLMI.ColorHeight.MachineCheck
/-! # Doubling a rank uses the literal two as a small operand -/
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


theorem rankings (hn : 0 < n) (hh : n ≤ 2^h) :
    clean (tree (WLMI.Ranks.countCode (K:=K) (m:=m) hn hh).program) := by
  apply clean.seq
  · exact clean.pair rfl (clean.seq rfl (Orders.sort rfl hn))
  · apply clean.table
    apply clean.seq rfl
    apply Orders.bisect
    rfl

theorem twice (L : Laws C) (hk : 1 ≤ k) {a : Twin.Tree} (ha : plain a) (x : History.V) :
    C.safe k (.seq (.pair (tree (Build.natural (K:=K) (X:=X) 2).program) a)
      (.atom .nmul)) x := by
  apply C.seq (C.pair (C.free rfl) (C.free ha))
  apply L.nat_times
  left
  simp only [Build.natural,Build.seq,Build.atom,Twin.tree,Twin.instruction,C.out_seq,C.out_pair]
  rw [C.out_atom (o:=.index (2+1) 2) rfl,C.out_atom (o:=.val (2+1)) rfl]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hk

theorem row (L : Laws C) (hk : 1 ≤ k) (hn : 0 < n) (hh : n ≤ 2^h) (m : ℕ) (x : History.V) :
    C.safe k (tree (WLMI.Ranks.rowCode (K:=K) hn hh m).program) x := by
  apply C.seq (C.free (clean.linear (rankings hn hh)))
  apply C.table; intro i
  apply C.seq _ (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  exact C.pair (C.free rfl) (twice L hk rfl _)

theorem column (L : Laws C) (hk : 1 ≤ k) (hn : 0 < n) (hh : n ≤ 2^h) (hm : 0 < m)
    (hu : m ≤ 2^h) (x : History.V) :
    C.safe k (tree (WLMI.Ranks.columnCode (K:=K) hn hh hm hu).program) x := by
  apply C.seq
  · exact C.free (clean.linear (clean.pair
      (clean.seq rfl (Orders.scatter (Buffers.balanced _ hm hu))) (clean.seq rfl (rankings hn hh))))
  apply C.table; intro i
  apply C.branch (C.free rfl) _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  exact C.pair (C.free rfl) (twice L hk rfl _)

end WLMI.ThreadBits.Scanning
