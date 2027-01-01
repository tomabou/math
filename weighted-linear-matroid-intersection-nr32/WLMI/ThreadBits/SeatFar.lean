import WLMI.ThreadBits.SeatWarm
import WLMI.Uniformity.TwinFar

/-! # Entering the far program with a bounded and empty journal -/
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

theorem openFar (n r : ℕ) : plain (tree (Far.openCode (K:=K) (n:=n) (r:=r)).program) :=
  fork (fork rfl (fork (fork (cat rfl (scores _ _)) rfl) rfl)) rfl

theorem runInitial (h : Wide.Returning C F T) (hq : Selector C F Q)
    (x : Copanel.Input K n r) (ha : PackOK C.g l b x.1) :
    C.safe (prepareFee C F n r l b) (tree (Far.initialCode Q T).program)
      ((warmInput C n r).repr x) := by
  let y := Layer.double x.2.1
  let w := Copanel.net x.2.2 y
  have hp := prepare h hq ha w
  apply C.pair (C.free rfl)
  apply C.seq _ (C.free (openFar _ _))
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply Runs.use _ _ hp.check
  apply Runs.plain rfl
  simp only [Build.limit]
  threadOut C
  erw [C.repr (p:=Layer.doubleCode) (Twin.Proofs.WLMI.Layer.doubleCode C.link) x.2.1,
    C.repr (p:=Copanel.netCode) (Twin.Proofs.WLMI.Copanel.netCode C.link) (x.2.2,y)]
  rfl

def spaceCost (C : Machine K) (n r l b : ℕ) :=
  basisCost C r b + basisCost C r (sideCost C n r l b) + C.g.loss

theorem runEnter (h : Wide.Returning C F T) (hq : Selector C F Q)
    (m : ℕ) (x : Far.Request K n r p) (ha : PackOK C.g l b x.2.1) :
    C.safe (prepareFee C F n r l b) (tree (Far.enter (l:=p) Q T m).program)
      (.prod ((Shape.letters C p).repr x.1) ((warmInput C n r).repr x.2)) ∧
    PivotBits.Joint C.g (PivotBits.Wide.BaseCells (Far.primer Q T m x.2)) (spaceCost C n r l b) ∧
    Panel.Space (Far.primer Q T m x.2) (r+r) := by
  constructor
  · apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact runInitial h hq x.2 ha
  constructor
  · have hz := (task h ha (Copanel.net x.2.2.2 (Layer.double x.2.2.1))).seat Q
    exact reserve m (x.2.2.2,Portal.head (Copanel.setUp Q T x.2),Far.origin Q T x.2) hz.pieces
  · constructor
    · intro i
      exact (show 0+(r+r) = r+r by omega) ▸ Panel.embed_quiet (d:=m) (s:=0)
        (A:=(Far.origin Q T x.2).1 i)
    · intro e
      exact (show 0+(r+r) = r+r by omega) ▸ Panel.embed_quiet (d:=m) (s:=0)
        (A:=(Far.origin Q T x.2).2 e)

end WLMI.ThreadBits.Seats
end
