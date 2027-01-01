import FastLDMI.Blocking.Pipe.Tier.LiteStrokes

/-! Transfer the physical desk transcript in one pass. The marks are emitted while each table is still owned by that transition. -/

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

abbrev NodeEvent (q : Room d) (I K : Type) :=
  StageEvent I (Shipment I X K) (Mail X I K) (Station q I K)

theorem id_pulse (y : Pulse I Q) : relayPulse id y = y := by cases y;simp [relayPulse]

theorem deliver_log (b : Stage w rq) (e : w.H ⊆ w.T)
    {xs us : List (Shipment I X K)} {ys : List (Mail X I K)} {es : List (DeskEvent I X K)}
    {t : Option (Physical I X K)} {r : Physical I X K} {p : Station rq I K}
    (l : Log (desk w) r xs ys win bill es t)
    (m : us.map (protect w.H) = xs) (h : Coupled w rq r p) :
    ∃ zs u, Log (device b).driver p us ys win bill zs u ∧
      zs.flatMap (mark b) = es.flatMap (paidMark w) ∧
      LocalSplits w.T (es.flatMap (paidMark w)) := by
  induction l generalizing p us with
  | wait a =>
    have k := List.map_eq_nil_iff.mp m
    subst us
    obtain ⟨_,j,_⟩ := (emulates b).need h a
    exact ⟨_,_,.wait j,rfl,by simp [LocalSplits]⟩
  | @receive s f x xs ys win bill es t a l ih =>
    obtain ⟨_,j,y⟩ := (emulates b).need h a
    cases us with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨rfl,d⟩ := List.cons.inj m
      obtain ⟨_,_,u,l,k⟩ := ih d (y z)
      refine ⟨_,_,.receive j u,?_,?_⟩
      · rw [List.flatMap_cons,List.flatMap_cons,registered b h,l]
      intro f v
      rw [List.flatMap_cons,List.mem_append] at v
      exact v.elim (noReceive (w:=w) _ _ _) (k _)
  | @send s y v xs ys win bill es u a l ih =>
    obtain ⟨y,v,j,rfl,n⟩ := (emulates b).give h a
    obtain ⟨_,_,u,l,k⟩ := ih m n
    rw [id_pulse]
    refine ⟨_,_,.send j u,?_,?_⟩
    · rw [List.flatMap_cons,List.flatMap_cons,l]
      exact congrArg (· ++ _) (marked b h y).symm
    intro f t
    rw [List.flatMap_cons,List.mem_append] at t
    exact t.elim (noSend h.1 e _ _) (k _)
  | hit a x =>
    have k := List.map_eq_nil_iff.mp m
    subst us
    obtain ⟨y,v,j,rfl,n⟩ := (emulates b).give h a
    rw [id_pulse] at x ⊢
    refine ⟨_,_,.hit j x,?_,?_⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using (marked b h y).symm
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using noSend h.1 e y

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

