import FastLDMI.Blocking.Pipe.Tier.LiteVisibleMain

/-! All front and desk behavior depends on the supplied diagonal only through that stage’s own tile, even on arbitrary physical states. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}
variable {B : I → I → K}

theorem sense_tile (w : Zone I X K) (rq : Room w.plan.slot)
    (v : block w.H A = block w.H B) :
    (front w rq A).poll = (front w rq B).poll := by
  funext M x
  have h : (front (use w B) rq A).poll M x = (front (use w B) rq B).poll M x := by
    rw [front_poll (w:=use w B) (A:=A) v,front_poll (w:=use w B) (A:=B) rfl]
  exact h

theorem walk_tile (w : Zone I X K) (v : block w.H A = block w.H B) (u : Locker q I K)
    (p : (Duty I X K)) (cold : X → Option I) (ps : (List (Option I))) (sk : Bool) (e : X)
    (a : Option X) (x : I → K) (h : Hook I X K) :
    Parcel.walk (use w A) u p cold ps sk e a x h =
      Parcel.walk (use w B) u p cold ps sk e a x h := by
  have wv : weak w.plan A x (ps.headD none) = weak w.plan B x (ps.headD none) := by
    cases ps.headD none with
    | none => rfl
    | some i => exact congrFun v i
  simp only [Parcel.walk,use,wv]

theorem render_tile (b : Stage w rq) (v : block w.H A = block w.H B)
    (m : Inbox I K) (u : Locker rq I K) (cold : X → Option I) (ps : (List (Option I))) (g : (Gear I X K)) :
    residentRender b A m u cold ps g = residentRender b B m u cold ps g := by
  cases g with
  | walk => exact congrArg some (walk_tile w v ..)
  | _ => rfl

theorem desk_tile (b : Stage w rq) (v : block w.H A = block w.H B) :
    residentOut b A = residentOut b B := by
  funext m x
  have e : residentSent b A m x = residentSent b B m x :=
    render_tile (readAt (granted b x.stock) 0) v ..
  simp only [residentOut,e]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

