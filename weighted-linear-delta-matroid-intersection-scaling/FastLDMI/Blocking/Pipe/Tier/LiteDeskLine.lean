import FastLDMI.Blocking.Pipe.Tier.LiteShortMark

/-! Dispatch from a sealed station. A no-output poll has no hidden stroke. A successful one posts exactly the two original pointer addresses. -/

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

def deskChip (b : Stage w rq) (A : I → I → K) :
    Chip I K (clear w) (owed w) where
  State := Station rq I K
  Note := (Stroke I X K)
  bank := Station.balance
  poll M y := residentOut b A M y
  take _ y x := inbound b y x

theorem desk_read (b : Stage w rq) (A : I → I → K)
    (M : Inbox I K) (s : Station rq I K) (x : (Shipment I X K)) :
    (deskChip b A).take M (sealed s) x =
      ⟨(sealed (inbound b s x).value.1,(inbound b s x).value.2),(inbound b s x).cost⟩ :=
  pack_in b s x

theorem idle_stroke (b : Stage w rq) {s : Station rq I K}
    (h : (outbound b s).value.1 = none) : (outbound b s).value.2 = [] := by
  cases e : sent b s <;> simp only [outbound,e] at h ⊢
  contradiction

theorem desk_poll (b : Stage w rq) (h : block w.H A = w.diag)
    {s : Station rq I K} {M : Inbox I K} (l : Loaded b.area w.matrix M C)
    (v : Authorized w rq C E s) :
    (deskChip b A).poll M (sealed s) =
      ⟨(relayOut (Station.dispatch s.cold s.pending) sealed (outbound b s).value.1,
        (outbound b s).value.2),(outbound b s).cost⟩ :=
  pack_out b h l v

theorem outgoing (b : Stage w rq)
    {s t : Station rq I K} {e : Pulse I (Mail X I K)}
    (a : Authorized w rq C E s) (g : C ⊆ E) (q : (device b).driver s = .give e t) :
    (owed w).aligned (e.bill.stock E) e (relayPulse (Station.dispatch s.cold s.pending) e) := by
  refine ⟨rfl,rfl,?_⟩
  rw [relayPulse]
  dsimp only
  cases y : e.message with
  | none => exact .none
  | some m =>
    obtain ⟨l,r⟩ := a.mail b g q (Option.mem_def.mpr y)
    exact .some ⟨_,_,rfl,l.more subset_union_left,r.more subset_union_left⟩


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

