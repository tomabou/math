import FastLDMI.Blocking.Pipe.Tier.HandleLayerMap

/-! Complete direct reconstruction is natural in an arbitrary row interpretation. The equality of metered results includes every parser and registry operation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

namespace Translation

variable {f : Translation I U K} {s : Table q I U}

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
variable {r : Tagged.Rows I U} {w : Zone I X K}

theorem descend_ok (h : f.row r.zero = 0) (w : Zone I X K)
    (q : Room w.plan.slot) (bot : List (Reply I U))
    (L : Finset I) (hs : List (Finset I)) (zs : List (Slip I X U)) :
    Wire.descend (Station.use w (f.matrix r.matrix)) q (bot.map f.reply) L hs
      (zs.map f.slip) = f.shipment (Tagged.descend r w q bot L hs zs) := by
  induction hs generalizing L zs with
  | nil => exact f.origin_ok bot
  | cons H hs ih =>
    cases zs with
    | nil => exact f.origin_ok bot
    | cons z zs =>
      have u : reduced (Station.use w (f.matrix r.matrix)) L H = reduced w L H := rfl
      simp only [List.map_cons,Wire.descend,Tagged.descend,u,ih,slip]
      let x := Tagged.descend r w q bot (reduced w L H).value hs zs
      have d : Parser.decode (z.2.map f.stroke) (f.shipment x).value.2 =
          project (List.map f.turn) (Parser.decode z.2 x.value.2) :=
        f.decode_ok z.2 x.value.2
      rw [d]
      dsimp only [project]
      rw [up_ok h]
      rfl

theorem direct_ok (h : f.row r.zero = 0) (w : Zone I X K)
    (q : Room w.plan.slot) (hs : List (Finset I)) (bs : List (Bid D I U))
    (u : Compact I X U) :
    Wire.direct (Station.use w (f.matrix r.matrix)) q hs (bs.map f.bid) (f.compact u) =
      project f.chart (Tagged.direct r w q hs bs u) := by
  simp only [Wire.direct,Tagged.direct,compact,descend_ok h,compile_ok]
  rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

