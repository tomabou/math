import WLMI.ThreadBits.SeatSide

/-! # The actual seat selector and its complement on arbitrary inputs -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

abbrev result (h : Wide.Returning C F T) (hq : Selector C F Q) :=
  codomainOf (Twin.Proofs.WLMI.Copanel.prepareCode C.link Q Q hq.mirror T T h.mirror)

theorem runNorm (h : Wide.Returning C F T) (hq : Selector C F Q)
    {Y : Mat K r (n+r)} (hy : Table C.g Y b) (f : Fin r → Fin (n+r)) :
    C.safe (baseFee C F r b) (tree (Copanel.normCode Q T).program)
      (.prod (C.matrix Y) ((Wide.positions (n+r) r).repr f)) := by
  let X := Normalize.minor Y f
  have hx : Table C.g (X : Sq K r) b := hy.select f
  refine Runs.use (.prod (C.matrix (X⁻¹ : Sq K r)) (C.matrix Y)) ?_
    (C.mono (hq.mul _ _ hy) (Nat.le_add_left ..))
  apply Runs.pair
  · refine Runs.seq (y:=C.matrix X) ?_ ((h.one.invert X hx).mono
      ((le_max_right ..).trans (Nat.le_add_right ..)))
    exact Runs.plain rfl (C.repr (p:=Normalize.minorCode)
      (Twin.Proofs.WLMI.Normalize.minorCode C.link) (Y,f))
  · exact Runs.plain rfl (C.out_fst _)

theorem prepare (h : Wide.Returning C F T) (hq : Selector C F Q)
    (ha : PackOK C.g l b A) (w : Wt (n+n)) :
    Runs C (prepareFee C F n r l b) (tree (Copanel.prepareCode Q T).program)
      ((argument h).repr (A,w)) ((result h hq).repr (Copanel.prepare Q T A w)) := by
  let x := Copanel.task T A w
  let q := prepareFee C F n r l b
  have hx := task h ha w
  have hc := pick h hq hx
  refine ⟨?_,C.repr (p:=Copanel.prepareCode Q T)
    (Twin.Proofs.WLMI.Copanel.prepareCode C.link Q Q hq.mirror T T h.mirror) (A,w)⟩
  apply Runs.use _ ((runTask h ha w).mono (show Wide.queryFee C F r b ≤ q by
    unfold q prepareFee baseFee; omega))
  apply C.pair ((runY h hx).mono (by unfold q prepareFee; omega)).check
  apply C.pair
  · apply Runs.use _ _ (C.mono (runNorm h hq hx.side (Copanel.pick Q x))
      (show baseFee C F r (sideCost C n r l b) ≤ q from Nat.le_add_left ..))
    apply Runs.pair (runSide h hx)
    exact ⟨hc,C.repr (p:=Copanel.pickCode Q T)
      (Twin.Proofs.WLMI.Copanel.pickCode C.link Q Q hq.mirror T T h.mirror) x⟩
  · exact C.pair hc (C.pair (C.seq hc (C.free (rest _))) (C.free rfl))

end WLMI.ThreadBits.Seats
end
