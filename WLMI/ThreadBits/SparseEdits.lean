import WLMI.ThreadBits.SparseChoices
import WLMI.ThreadBits.DelayHistory

/-! # Sparse maintenance on untrusted search trees and update metadata -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open Pending (Valid updateFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a : ℕ}
    {J : Kit K r n h l} {p q : Dict K r n} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem plain_opt {u v w : Twin.Tree} (ha : plain u = true) (hb : plain v = true)
    (hc : plain w = true) : plain (.option u v w) = true := by rw [plain,ha,hb,hc]; rfl

theorem Sound.delE (hs : Sound C J) : plain (tree (Sparse.removeECode J).program) = true :=
  fork (fork rfl (fork rfl (cat rfl hs.buffer.change))) (fork (cat rfl (hs.cols.erase rfl)) rfl)

theorem Sound.delI (hs : Sound C J) : plain (tree (Sparse.removeICode J).program) = true := by
  apply fork
  · repeat first | exact Pending.change_plain | apply cat | apply fork | apply plain_opt | apply Trees.plain_branch | rfl
  exact fork rfl (cat rfl (plain_opt rfl rfl (cat rfl (hs.rows.erase rfl))))

theorem Sound.repair (hs : Sound C J) (d t : ℕ) :
    plain (tree (Sparse.repairCode J d t).program) = true :=
  Trees.plain_branch rfl (cat rfl (hs.rebuild d t))
    (fork (cat rfl (hs.cols.erase rfl)) (cat rfl (hs.rows.erase rfl)))

def code (C : Machine K) (p q : Dict K r n) : V :=
  .prod ((Pending.store C r n (outer r) (inner r)).repr p)
    ((Pending.store C r n (outer r) (inner r)).repr q)

def triple (y : Triple r n) : V :=
  .prod (.nat y.1.val) (.prod (.nat y.2.1.val) (.nat y.2.2.val))

theorem Sound.base (hs : Sound C J) (L : Laws C) (t : ℕ) (F : Shapes)
    (hp : Pending.Valid C p a b) (hq : Pending.Valid C q a b) (y : Triple r n)
    (hx : x.fst.fst = code C p q) (hy : x.snd.fst = triple y) :
    C.safe (updateFee C F r a b) (tree (Sparse.baseCode J t F).program) x := by
  apply C.pair
  · apply C.pair
    · apply C.seq (C.free rfl)
      dsimp only [Build.meter,Build.limit]; threadOut C
      simp only [Value.fst, Value.snd] at hx hy
      rw [hx,hy]
      exact hp.update L F J.pos J.size y.1 y.2.2
    · apply C.seq (C.free rfl)
      dsimp only [Build.meter,Build.limit]; threadOut C
      simp only [Value.fst, Value.snd] at hx hy
      rw [hx,hy]
      exact hq.update L F J.pos J.size y.2.1 y.2.2
  · apply C.free
    apply fork _ (cat rfl hs.buffer.change)
    repeat first | exact Pending.change_plain | apply cat | apply fork | apply plain_opt | apply Trees.plain_branch | rfl

theorem Sound.commit (hs : Sound C J) (L : Laws C) (d t : ℕ) (F : Shapes)
    (hp : Pending.Valid C p a b) (hq : Pending.Valid C q a b) (y : Triple r n)
    (hx : x.fst.snd.fst.fst = code C p q) (hy : x.snd.fst = triple y) :
    C.safe (updateFee C F r a b) (tree (Sparse.commitCode J d t F).program) x := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    apply hs.base L t F hp hq y
    · dsimp only [Build.meter,Build.limit]; threadOut C; exact hx
    · dsimp only [Build.meter,Build.limit]; threadOut C; exact hy
  · exact C.free (fork rfl (hs.repair d t))

theorem Sound.pop (hs : Sound C J) (L : Laws C) (d t : ℕ) (F : Shapes)
    (hp : Pending.Valid C p a b) (hq : Pending.Valid C q a b) (y : Triple r n)
    (hx : x.snd.snd.snd.fst.fst = code C p q) (hy : x.snd.fst = triple y) :
    C.safe (updateFee C F r a b) (tree (Sparse.popCode J d t F)) x := by
  apply C.seq (C.free rfl)
  apply hs.commit L d t F hp hq y
  · simp only [id,Sparse.moveCode,Build.meter,Build.limit,Build.pair]; threadOut C; exact hx
  · simp only [id,Sparse.moveCode,Build.meter,Build.limit,Build.pair]; threadOut C; exact hy

end WLMI.ThreadBits.SparseChecks
end
