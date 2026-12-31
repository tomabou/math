import Rank2.OnlineStrips.Arrange
import Rank2.Forest.CurtainRenew

/-! After the balanced updates, execute the scalar corrections
on the verified site list and expose the new physical certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open scoped Classical
variable [Fintype J] [Address J] [Listing J]
    {v : Code A s.wire}
    {left : Bank A (Line m) J} {right : Bank A J (Line m)}
    {core : Bank A (Line m) (Line m)}

variable [Fintype T]

noncomputable def expose (W : Renovate.Storage Z (Sum.elim e q)) (s : Curtain Y e)
    (v : Code A s.wire)
    (left : Bank A (Line m) J) (right : Bank A J (Line m))
    (core : Bank A (Line m) (Line m)) :
    Flow (Both A W.wire) (fun z : Curtain Z (Sum.elim e q) => z.wire) :=
  .send (Curtain.materialize W)
    (.pair .snd (.seq .fst (revise (s.frames v) (Renovate.load W) (s.view v)
      left right core)))

namespace Correction
variable (w : Correction s v left right core c b)
  (t : Group Z (Sum.elim e q))

@[macro_inline] def output (v' : Packet A t) :
    FF' (expose (Group.value A t) s v left right core) (resume (A:=A)) c 7 := by
  exact FF'.send (view:=resume (A:=A)) (V:=fun z : Curtain Z (Sum.elim e q) => z.wire)
    v'.bundle (EC.pair EC.snd (EC.seq EC.fst (w.many v'.sites)))

@[macro_inline] def post (x : Layout Z) (k : Columns (Sum.elim e q)) :
    FF' (expose (Group.value A t) s v left right core)
      (resume (A:=A)) c (7+Packet.units m (Fintype.card (I ⊕ T))+1) :=
  preload (P:=fun _ => True) (fun _ => Packet.setup A x k t) trivial
    (Packet.price A x k t).1 (Packet.price A x k t).2 (fun p _ => w.output t p)
end Correction
end Rank2.OnlineStrips
