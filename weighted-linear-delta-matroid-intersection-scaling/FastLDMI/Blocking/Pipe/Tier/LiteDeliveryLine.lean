import FastLDMI.Blocking.Pipe.Tier.LiteReview

/-! The last relay carries only a right-hand cold pointer, whose ticket has been delivered by the time this wire is read. -/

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
open Hardware
namespace Hardware

open Station

structure Envelope (X I K : Type) where
  body : (Mail X I K)
  key : Option I

def carrying (m : (Mail X I K)) (k : Option I) : Envelope X I K :=
  ⟨{m with y := opaqueRow k m.y},k⟩

def Settled (A : I → I → K) (C : Finset I) (m : (Mail X I K)) (a : Envelope X I K) :=
  (∀ i, a.key = some i → i ∈ C ∧ m.y = A i) ∧ a = carrying m a.key

def arrival (A : I → I → K) (X : Type) : Cable I (Mail X I K) where
  Wire := Envelope X I K
  rel := Settled A
  grow := by
    rintro C E x y p ⟨r,e⟩
    exact ⟨fun i l => ⟨p (r i l).1,(r i l).2⟩,e⟩

def unwrap (s : Domain I) (M : Inbox I K) (u : Envelope X I K) : (Mail X I K) :=
  {u.body with y := openRow (cacheImage s M) u.key u.body.y}

theorem settle (a : Lite.Layout I q) (h : Loaded a.area A m₀ C)
    {u : Envelope X I K} (f : Settled A C msg u) :
    unwrap a.area m₀ u = msg := by
  have e := reheated a h f.1
  obtain ⟨_,w⟩ := f
  rw [w,unwrap]
  simp only [carrying,e]

def attest {P : Type} (p : Finset I → P → Prop)
    (t : ∀ {C E x}, C ⊆ E → p C x → p E x) : Cable I P where
  Wire := P
  rel C x y := x = y ∧ p C x
  grow := fun h a => ⟨a.1,t h a.2⟩

def initial (I X K : Type) [LinearOrder I] [Fintype I] : Cable I (Shipment I X K) :=
  attest (fun C z => Pledged C z.2) (fun h p => p.more h)

def half (w : Zone I X K) : Cable I (Shipment I X K) :=
  attest (fun C z => Pledged C z.2 ∧ Pledged C (preA w.plan w.T z))
    (fun h r => ⟨r.1.more h,r.2.more h⟩)

def clear (w : Zone I X K) : Cable I (Shipment I X K) :=
  attest (Station.Cleared w) (fun h r => ⟨r.raw.more h,r.one.more h,r.two.more h⟩)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

