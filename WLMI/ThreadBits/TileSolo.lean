import WLMI.ThreadBits.TilePrice

/-! # The single-row query on an arbitrary page and node -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Model WLMI.Chase WLMI.Ordering
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b l j m r w h u χ : ℕ} {x : V} {B : Panel.Pack K n d k}
    {α : Weave.Good K l} {J : Bands.Rack K n h}


private theorem offset (C : Machine K) {X : Type} (lo : ℕ) (y : V) :
    C.out (tree (Build.natural (K:=K) (X:=X) lo).program) y = .nat lo := by
  simp only [Build.natural,Build.seq,Build.atom,tree,Twin.instruction,C.out_seq]
  rw [C.out_atom (o:=.index (lo+1) lo) rfl,C.out_atom (o:=.val (lo+1)) rfl]
  rfl

theorem queryCode (hn : 0 < n) (P : Bands.Page K n d k) (lo w : ℕ)
    (hv : PivotBits.Joint C.g (PivotBits.Wide.Values P.box) b) (z : Chase.Node n) :
    C.safe b (tree (Bands.queryCode (K:=K) (k:=k) (d:=d) hn lo w).program)
      ((domainOf (Twin.Proofs.WLMI.Bands.queryCode C.link hn lo w)).repr (P,z)) := by
  apply C.seq (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    apply dots _ (TileChecks.tile (Panels.P hv) P.sorting lo w)
    simp only [Bands.sliceC]
    threadOut C
    erw [offset C]
    exact C.repr (p:=Bands.sliceCode w) (Twin.Proofs.WLMI.Bands.sliceCode C.link w)
      (P.box.2.P,P.sorting,lo)
  · apply mix _ (TileChecks.tile (Panels.Q hv) P.sorting lo w)
    simp only [Bands.sliceC]
    threadOut C
    erw [offset C]
    exact C.repr (p:=Bands.sliceCode w) (Twin.Proofs.WLMI.Bands.sliceCode C.link w)
      (P.box.2.Q,P.sorting,lo)

end WLMI.ThreadBits.Panels
