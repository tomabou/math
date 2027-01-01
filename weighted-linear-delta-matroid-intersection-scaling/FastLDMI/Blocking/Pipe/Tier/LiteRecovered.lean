import FastLDMI.Blocking.Pipe.Tier.LitePortion

/-! Recover an admitted strip segment from one exact credit transcript and its lower replay. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

variable {msgs msg : List (Mail X I K)} {payload : List (Shipment I X K)} {bill₁ bill₂ : Spool.Bill I}

theorem recovered (b : Stage w rq) (μ : List X)
    {s : Sheet lower.stack}
    {packets : List (Packet I X K)} {es : List (CreditEvent I X K)}
    {t : Option (Finset I × (Cursor I X K))}
    (g : Scheme w.T w.H w.plan.base w.matrix) (o : StrictAnti w.plan.ord)
    (input : Spool.Row (unpack w.ports w.plan w.sources w.live) none msgs packets win bill)
    (req : Spool.Row (front w) (frontStart w.plan) packets payload win bill₁)
    (desklog : Log (credit w) (∅,rearStart w.plan w.matrix w.T μ) payload msg win bill₂ es t)
    (l : Roll lower msg win s) :
    ∃ r, Roll (launch b μ lower) msgs win r ∧ Short b μ lower r ∧
      (portion b μ lower r).2 = s ∧
      (portion b μ lower r).1.1 = msgs.map (liveBit w.plan w.live) ∧
      (portion b μ lower r).1.2 = es.flatMap (creditMark w.matrix w.live w.plan) ∧
      LocalSplits w.T (portion b μ lower r).1.2 := by
  have e : enough w (∅,rearStart w.plan w.matrix w.T μ) (prepared w μ) :=
    ⟨rfl,∅,.initial g o⟩
  obtain ⟨_,_,_,h,q,v⟩ := (desk_sim w).log (marked_desk w) desklog e
  obtain ⟨zs,p,r⟩ := (Sensor.emulates w rq).trace req (Sensor.initial g rq)
    (us:=packets) (by simp)
  obtain ⟨_,_,d,y,k⟩ := deliver_log b g.later h p (start_ok g rq μ)
  have f : win = true → zs ≠ [] := by intro h;subst win;exact r.out
  have u : win = true → msg ≠ [] := by
    intro h;subst win;rw [←q]
    exact fun e => d.row.out (List.map_eq_nil_iff.mp e)
  obtain ⟨_,_,_,j,m⟩ := handover_rows w q u
  obtain ⟨_,_,x⟩ := row_roll m l
  obtain ⟨_,_,a⟩ := row_roll j x
  have z := mount_roll d a
  obtain ⟨_,_,t⟩ := row_roll (prefetch_row (preB w.plan w.T) f) z
  obtain ⟨_,_,t⟩ := row_roll (prefetch_row (preA w.plan w.T) f) t
  obtain ⟨_,_,t⟩ := row_roll r t
  obtain ⟨_,_,i⟩ := logExists input
  refine ⟨_,mount_roll i t,?_,rfl,i.flags (live_rule ..),y.trans v,by simpa only [portion,y] using k⟩
  apply short_log
  dsimp only
  rw [y,d.count,←h.count]
  exact collectLoop_size w _

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

