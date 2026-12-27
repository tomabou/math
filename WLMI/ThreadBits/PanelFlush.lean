import WLMI.ThreadBits.PanelPush

/-! # Mixed-product hypotheses needed by journal compaction -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r : ℕ} {x : V} {B : Pack K n d k} {H : Press K l n d k τ}
    {α : Weave.Good K l}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Ready (C : Machine K) (α : Weave.Good K l) (H : Press K l n d k τ) (b j : ℕ) : Prop where
  mirror : Twin.Records.WLMI.Panel.Press C.link H H
  first : Mixed.Ready C α b j H.first
  second : Mixed.Ready C α b j H.second

omit [DecidableEq K] in
theorem transpose {X : Tab K m r} {g : Gauge K} (h : Table g (Matrix.of X) b) :
    Table g (Matrix.of (Panel.trans X)) b := by
  obtain ⟨D,hD,hd,hx⟩ := h
  exact ⟨D,hD,hd,fun i j => hx j i⟩

theorem toP (B : Pack K n d k) :
    C.out (tree (Build.table (f:=Panel.left (K:=K) (n:=n) (d:=d) (k:=k)) Panel.leftCode).program)
      ((pack C n d k).repr B) = C.matrix (Panel.left B) :=
  C.repr (p:=Build.table (f:=Panel.left) Panel.leftCode)
    (.table n (Twin.Proofs.WLMI.Panel.leftCode C.link)) B

theorem toQ (B : Pack K n d k) :
    C.out (tree (Build.table (f:=Panel.right (K:=K) (n:=n) (d:=d) (k:=k)) Panel.rightCode).program)
      ((pack C n d k).repr B) = C.matrix (Panel.right B) :=
  C.repr (p:=Build.table (f:=Panel.right) Panel.rightCode)
    (.table (n+n) (Twin.Proofs.WLMI.Panel.rightCode C.link)) B

theorem Ready.flush (hp : Ready C α H b j) (hv : Joint C.g (Values B) b) (s : ℕ) :
    C.safe j (tree (Panel.flushCode H).program)
      (.prod ((Shape.letters C l).repr α.val) (.prod ((pack C n d k).repr B) (.nat s))) := by
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair
  · apply C.seq (C.free rfl)
    threadOut C
    erw [toP (C:=C) B,C.repr (p:=Panel.transCode)
      (Twin.Proofs.WLMI.Panel.transCode C.link) B.2.P]
    exact hp.first _ _ (plainLeft hv) (transpose (P hv))
  · apply C.seq (C.free rfl)
    threadOut C
    erw [toQ (C:=C) B,C.repr (p:=Panel.transCode)
      (Twin.Proofs.WLMI.Panel.transCode C.link) B.2.Q]
    exact hp.second _ _ (plainRight hv) (transpose (Q hv))

theorem Ready.clear (hp : Ready C α H b j) {z : Journal K n d k}
    (hv : Joint C.g (Values z.B) b) :
    C.safe j (tree (Panel.clearCode H).program)
      (.prod ((Shape.letters C l).repr α.val)
        (.prod ((pack C n d k).repr z.B) (.prod (.nat z.s) (.nat z.count)))) := by
  apply C.pair _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  exact hp.flush hv z.s

theorem Ready.roll (hp : Ready C α H b j) {z : Journal K n d k}
    (hv : Joint C.g (Values z.B) b) :
    C.safe j (tree (Panel.rollCode H).program)
      (.prod ((Shape.letters C l).repr α.val)
        (.prod ((pack C n d k).repr z.B) (.prod (.nat z.s) (.nat z.count)))) :=
  C.branch (C.free rfl) (hp.clear (z:=z) hv) (C.free rfl)

end WLMI.ThreadBits.Panels
end
