import FastLDMI.Blocking.Pipe.Tier.LiteLeased

/-! Authorization invariant at every speculative desk instruction. Prior grants are settled and the desk can add to the pending set without making those addresses immediately readable. -/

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
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}










variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Station

def Authorized (w : Zone I X K) (q : Room w.plan.slot) (C E : Finset I) (s : Station q I K) :=
  ∃ p G, Coupled w q p s ∧ Leased w G p ∧ p.1.1 ⊆ C ∧ G ⊆ E

theorem Authorized.initial (h : Scheme w.T w.H w.plan.base w.matrix)
    (o : StrictAnti w.plan.ord) (q : Room w.plan.slot) (μ : List X) :
    Authorized w q C E (start w q μ).value :=
  ⟨_,∅,start_ok h _ _,Provisioned.initial h o,empty_subset _,empty_subset _⟩

theorem Authorized.more (u : Authorized w rq C E slot) (h : C ⊆ C₁) (e : E ⊆ E₁) :
    Authorized w rq C₁ E₁ slot := by
  obtain ⟨p,G,y,k,f,l⟩ := u
  exact ⟨p,G,y,k,f.trans h,l.trans e⟩

theorem Authorized.prepaid (u : Authorized w rq C E slot) : slot.stock ⊆ C := by
  obtain ⟨_,_,y,_,f,_⟩ := u
  rwa [stock_eq y]

theorem Authorized.need (b : Stage w rq) (u : Authorized w rq C E slot)
    {f : (Shipment I X K) → Station rq I K}
    (h : (device b).driver slot = .need f) (t : Cleared w C cell) :
    Authorized w rq C E (f cell) := by
  obtain ⟨p,G,y,k,u,l⟩ := u
  cases e : desk w p with
  | give =>
    obtain ⟨_,_,i,_⟩ := (emulates b).give y e
    rw [h] at i;contradiction
  | need g =>
    obtain ⟨_,i,d⟩ := (emulates b).need y e
    rw [h] at i;cases i
    obtain ⟨a,c⟩ := k.need e (protect w.H cell)
    exact ⟨_,_,d _,a,c ▸ t.protected.limit u,l⟩

theorem Authorized.give (b : Stage w rq) (u : Authorized w rq C E slot)
    (h : (device b).driver slot = .give j₀ st₁) :
    Authorized w rq C (j₀.bill.stock E) st₁ := by
  obtain ⟨p,G,y,k,u,l⟩ := u
  cases e : desk w p with
  | need =>
    obtain ⟨_,i,_⟩ := (emulates b).need y e
    rw [h] at i;contradiction
  | give a d =>
    obtain ⟨_,_,i,t,v⟩ := (emulates b).give y e
    rw [h] at i;cases i
    obtain ⟨x,n⟩ := k.give e
    refine ⟨_,_,v,x,n ▸ u,?_⟩
    rw [t,expand_billed]
    exact union_subset_union l Subset.rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

