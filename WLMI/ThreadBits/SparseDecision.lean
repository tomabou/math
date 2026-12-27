import WLMI.ThreadBits.SparseUndo
import WLMI.ThreadBits.Selected

/-! # Selecting a pair of arbitrary positions in the sparse control program -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

abbrev edge (r n : ℕ) : Link (Triple r n) (Triple r n) :=
  Twin.pair Twin.same (Twin.pair Twin.same Twin.same)

abbrev ask (r n : ℕ) : Link (Ask r n) (Ask r n) :=
  Twin.pair Twin.same (Twin.stack (edge r n))

theorem Sound.attempt (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (x : TryIn J) (hz : Joint C.g (Stored x.2.1.1.1.2.1) b) :
    C.safe b (tree (Sparse.tryCode J).program)
      ((domainOf (Twin.Proofs.WLMI.Sparse.tryCode C.link J J hm)).repr x) := by
  apply L.option
  · apply C.seq (C.free rfl)
    apply hs.right L hz x.2.2.2
    · threadOut C; rfl
    · threadOut C; rfl
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

theorem Sound.node (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : NodeIn J) (hp : Joint C.g (Stored x.2.2.1.1.1.1.1) b)
    (hq : Joint C.g (Stored x.2.2.1.1.1.2.1) b) :
    C.safe b (tree (Sparse.nodeCode J d).program)
      ((domainOf (Twin.Proofs.WLMI.Sparse.nodeCode C.link J J hm d)).repr x) := by
  apply L.optRepr Twin.same (selectL J x.1 x.2.2.1 x.2.2.2.1)
  · apply C.seq (C.free rfl)
    apply hs.left L hp x.2.2.2.1
    · threadOut C; rfl
    · threadOut C; rfl
  · erw [C.out_seq]
    have he := C.repr (p:=Sparse.leftCode J) (Twin.Proofs.WLMI.Sparse.leftCode C.link J J hm)
      (x.1,x.2.2.1,x.2.2.2.1)
    refine Eq.trans ?_ he
    congr 1; threadOut C; rfl
  · exact fun _ => C.free rfl
  · intro e _
    apply C.seq (C.free rfl)
    threadOut C
    exact hs.attempt L hm (x.2.1,x.2.2.1,x.2.2.2,e) hq

theorem Sound.decide (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : Decision J) (hp : Joint C.g (Stored x.2.2.1.1.1.1.1) b)
    (hq : Joint C.g (Stored x.2.2.1.1.1.2.1) b) :
    C.safe b (tree (Sparse.decideCode J d).program)
      ((domainOf (Twin.Proofs.WLMI.Sparse.decideCode C.link J J hm d)).repr x) := by
  apply L.optRepr (ask r n) x.2.2.2
  · exact C.free rfl
  · threadOut C; rfl
  · exact fun _ => C.free rfl
  · intro u _
    apply C.seq (C.free rfl)
    threadOut C
    exact hs.node L hm d (x.1,x.2.1,x.2.2.1,u) hp hq

theorem Sound.query (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : StepIn J) (hp : Joint C.g (Stored x.2.1.1.1.1.1) b)
    (hq : Joint C.g (Stored x.2.1.1.1.2.1) b) :
    C.safe b (tree (Sparse.askCode J d).program)
      ((domainOf (Twin.Proofs.WLMI.Sparse.askCode C.link J J hm d)).repr x) := by
  apply C.pair (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  exact hs.decide L hm d (x.1.1,x.1.2.1,x.2.1,x.2.2.2) hp hq

end WLMI.ThreadBits.SparseChecks
end
