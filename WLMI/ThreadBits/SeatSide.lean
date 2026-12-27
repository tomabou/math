import WLMI.ThreadBits.SurveySelect
import WLMI.ThreadBits.SeatBasic

/-! # The dual weighted profile and its normalization -/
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

abbrev Selector (C : Machine K) (F : MM.Family s s s (s+s+d)) (Q : Copanel.Select K n r u) :=
  Scanning.Select C F Q

def prepareFee (C : Machine K) (F : MM.Family s s s (s+s+d)) (n r l b : ℕ) :=
  baseFee C F r b + basisCost C r b + Product.fee C F.rule (r+r) (frontCost C r b)
    + baseFee C F r (sideCost C n r l b)

theorem runSide (h : Wide.Returning C F T) (hx : Classified C x l b) :
    Runs C (prepareFee C F n r l b) (tree (Copanel.sideCode T).program)
      ((taskArg h).repr x) (C.matrix (Copanel.side x)) := by
  let q := prepareFee C F n r l b
  have hj := (front h hx).mono (show Product.fee C F.rule (r+r) b ≤ q by
    unfold q prepareFee baseFee; omega)
  have hh := (runH h hx).mono (show baseFee C F r b + basisCost C r b ≤ q by
    unfold q prepareFee; omega)
  have ht := h.one.inner (Copanel.H x.1 x.2.2.1) (Copanel.J x.1 x.2.2.1) hx.front
  refine ⟨?_,C.repr (p:=Copanel.sideCode T)
    (Twin.Proofs.WLMI.Copanel.sideCode C.link T T h.mirror) x⟩
  apply C.seq _ (C.free rfl)
  apply C.pair (C.seq hj.check (C.free rfl))
  apply C.seq _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair _ (C.free rfl)
  exact ((hh.pair hj).seq (ht.mono (by unfold q prepareFee; omega))).check

theorem pick (h : Wide.Returning C F T) (hq : Selector C F Q) (hx : Classified C x l b) :
    C.safe (prepareFee C F n r l b) (tree (Copanel.pickCode Q T).program)
      ((taskArg h).repr x) := by
  let w := - Copanel.mark x.2.1 x.2.2.2
  apply Runs.use ((Picker.matrixWeight C (n+r) r).repr (K:=ℚ) (Copanel.side x,w))
  · apply Runs.pair (runSide h hx)
    apply Runs.plain (cat (cat rfl (mark _ _)) rfl)
    threadOut C
    erw [C.repr (p:=Copanel.markCode) (Twin.Proofs.WLMI.Copanel.markCode C.link)
      (x.2.1,x.2.2.2)]
    exact C.repr (p:=Copanel.negCode) (Twin.Proofs.WLMI.Copanel.negCode C.link)
      (Copanel.mark x.2.1 x.2.2.2)
  · exact C.mono (hq.query _ _ hx.side) (by unfold prepareFee baseFee; omega)

end WLMI.ThreadBits.Seats
end
