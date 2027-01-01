import WLMI.ThreadBits.BufferPlain
import WLMI.Delay.SparseBuild

/-! # Sparse search and rebuild for the implemented pair of forests -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay
open WLMI.Twin (tree Value)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b : ℕ}
    {J : Kit K r n h l} {z : Box K r n (outer r) (inner r)} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Sound (C : Machine K) (J : Kit K r n h l) : Prop where
  cols : Trees.Sound C J.C
  rows : Trees.Sound C J.R
  buffer : Buffers.Plain J.H

theorem sound (L : Laws C) (hr : 0 < r) (hn : r ≤ n) (hh : n ≤ 2^h) (l : ℕ) :
    Sound C (Sparse.kit (K:=K) hr hn hh l) := by
  constructor
  · apply Trees.Sound.limit
    exact Trees.balanced L rfl l h (hr.trans_le hn) hh
  · apply Trees.Sound.limit
    exact Trees.balanced L rfl l h hr (hn.trans hh)
  · exact Buffers.balanced h (hr.trans_le hn) hh

theorem Sound.left (hs : Sound C J) (L : Laws C) (hz : Joint C.g (Stored z) b) (i : Fin r)
    (hx : x.snd.fst.fst.fst.fst.fst = Pending.handle C z) (hi : x.snd.snd = .nat i.val) :
    C.safe b (tree (Sparse.leftCode J).program) x := by
  apply L.option
  · apply C.seq (C.free rfl)
    threadOut C
    simp only [Value.fst, Value.snd] at hx hi
    rw [hx,hi]
    exact hs.cols.pick L (Pending.colTest L hz i)
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

theorem Sound.right (hs : Sound C J) (L : Laws C) (hz : Joint C.g (Stored z) b) (e : Fin n)
    (hx : x.snd.fst.fst.fst.snd.fst = Pending.handle C z) (he : x.snd.snd = .nat e.val) :
    C.safe b (tree (Sparse.rightCode J).program) x := by
  apply L.option
  · apply C.seq (C.free rfl)
    threadOut C
    simp only [Value.fst, Value.snd] at hx he
    rw [hx,he]
    exact hs.rows.pick L (Pending.rowTest L hz e)
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

theorem Sound.rebuild (hs : Sound C J) (L T : ℕ) :
    plain (tree (Sparse.allCode J L T).program) = true := by
  apply fork
  · apply cat _ (hs.cols.load rfl le_rfl (J.pos.trans_le J.size))
    exact fork rfl (fork rfl (cat (fork rfl (cat rfl hs.buffer.unload)) rfl))
  · exact cat rfl (hs.rows.load rfl J.size (J.pos.trans_le J.size))

end WLMI.ThreadBits.SparseChecks
end
