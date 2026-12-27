import WLMI.ThreadBits.SeatWarm

/-! # The complete warm digit given the profile selector and the portal bound -/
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

theorem redPanel (Q : Copanel.Select K n r u) (ha : PackOK C.g l b A) :
    Table C.g (Matrix.of (Copanel.redPanel Q A).2) (basisCost C r b) := by
  let f := Q.find (Skin.guide A.2.1) (Skin.zeros (fun _ => 1) r)
  have hh := (Wide.sides ha).2
  have hy := ((Wide.guideTable hh).select f).inverseAll.times hh
  rw [Fintype.card_fin] at hy
  exact hy

def tableauCost (C : Machine K) (n r l b : ℕ) :=
  tableCost C r (basisCost C r b) (basisCost C r (sideCost C n r l b))

theorem setUp (h : Wide.Returning C F T) (Q : Copanel.Select K n r u)
    (x : Copanel.Input K n r) (ha : PackOK C.g l b x.1) :
    Table C.g (Matrix.of (Copanel.setUp Q T x).tab.1.1) (tableauCost C n r l b) :=
  ((task h ha (Copanel.net x.2.2 (Layer.double x.2.1))).seat Q).table

def LastMirror (C : Machine K) (B : MM.Product K n n r v) :=
  Twin.Program C.link (Twin.pair (Pending.mat C n r) (Pending.mat C r n))
    (Pending.mat C n n) B.program B.program

theorem pass {m N k f j' : ℕ} {G : Three.Gear n N m k} {J : Spine.Kit K n m}
    {M : Spine.Motor K n r m f}
    (L : Laws C) (h : Wide.Returning C F T) (hq : Selector C F Q)
    (hB : LastMirror C B) (hl : LastProduct C B (basisCost C r b) j)
    (hf : prepareFee C F n r l b ≤ j)
    (x : Copanel.Input K n r) (ha : PackOK C.g l b x.1)
    (hr : C.safe j (tree (Copanel.redCode Q T).program) ((Wide.pack C n r).repr x.1))
    (hs : SpineChecks.Paid C G J M (basisCost C r b) (tableauCost C n r l b)
      (SpineChecks.count n) j') (hj : j' ≤ j) :
    JTrace C j (Copanel.pass Q T B G J M) ((warmInput C n r).repr x) := by
  refine JTrace.input (Copanel.arrange Q T B) x
    (Twin.Proofs.WLMI.Copanel.arrange C.link Q Q hq.mirror T T h.mirror B B hB)
    ?_ ((hs.digit L (x.2.2,Copanel.redPanel Q x.1,Copanel.setUp Q T x)
      (redPanel Q ha) (setUp h Q x ha)).mono hj)
  apply C.pair (C.free rfl)
  apply C.pair _ (runSet h hq hl hf x ha)
  apply C.seq (C.free rfl)
  threadOut C
  exact hr

end WLMI.ThreadBits.Seats
end
