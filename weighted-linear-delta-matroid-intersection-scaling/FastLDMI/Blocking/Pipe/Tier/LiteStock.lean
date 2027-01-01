import FastLDMI.Blocking.Pipe.Tier.LiteRepair

/-! Locality survives the stock checker for every shipment and every speculative branch, including unfunded deliveries. -/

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

variable {sl : Lane I K} {r : ContextA I K} {s : Front I X K}
    {w : Zone I X K} {m : ActiveTape X I K} {p : TaskB I X K}
    {f : Face I X K} {h : TrailB I X K} {tk : Chit I X K} {z : Shipment I X K}
    {v : Cursor I X K} {l : Packet I X K}

variable [Fintype I] [Fintype X]

theorem Ticket.ok (h : Ticket H z) (T : Finset I) (φ : I → I) :
    Local H (certify T φ z) := by
  cases z with
  | mk t r =>
    cases t with
    | item | leaf => trivial
    | fork =>
      rw [certify]
      split
      · exact h
      trivial

theorem take_ok (g : Care c T A v) (r : Ticket c.H z) :
    Care c T A (takeInput T z v) := by
  cases v with
  | idle φ m =>
    obtain ⟨u,a⟩ := g
    rw [takeInput,ingest.eq_def]
    split
    · exact ⟨u.packet _,a,trivial,trivial⟩
    · exact ⟨u.packet _,a⟩
    exact ⟨u,a⟩
  | read p m =>
    obtain ⟨u,a,b⟩ := g
    have n := r.ok T p.φ
    rw [takeInput,dig.eq_def]
    split
    next e q =>
      rw [q] at n
      exact ⟨u,a,b,n⟩
    exact ⟨u,a,b⟩
  | swallow p m t U =>
    obtain ⟨u,a,b⟩ := g
    have n := r.ok T p.φ
    rw [takeInput,eat.eq_def]
    split
    next e q =>
      rw [q] at n
      exact ⟨u,a,insert_subset n b⟩
    split <;> exact ⟨u,a,b⟩
  | _ => exact g

theorem raw_ok {q : List (Option I)} {y : Spool.Pulse I (Mail X I K)} {u : Cursor I X K}
    (g : Care w.plan w.T w.matrix v) (h : rawNext w q v = some (y,u)) :
    Care w.plan w.T w.matrix u := by
  cases v with
  | start =>
    rcases g with ⟨l,f⟩
    cases h;exact f.choose l
  | branch =>
    rcases g with ⟨l,f,_,j⟩
    cases h;exact f.branch l j _
  | bottom =>
    rcases g with ⟨l,f,_⟩
    cases h;exact f.bottom l _
  | flat =>
    rcases g with ⟨l,f⟩
    cases h;exact f.flat l _ _ _
  | walk =>
    rcases g with ⟨l,f⟩
    rw [rawNext,dispatchWalk] at h
    split at h <;> cases h <;> exact ⟨l,f⟩
  | pop =>
    rcases g with ⟨l,f⟩
    cases h;exact f.pop l _ _ _
  | confirm =>
    rcases g with ⟨l,f,b⟩
    cases h;exact ⟨l.tie ..,f.scheme,f.tail,b⟩
  | back =>
    cases h;exact after_ok g _
  | _ => cases h

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

