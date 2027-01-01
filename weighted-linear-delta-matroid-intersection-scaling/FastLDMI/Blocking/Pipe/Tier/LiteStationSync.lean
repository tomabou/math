import FastLDMI.Blocking.Pipe.Tier.LiteStationRead

/-! Every speculative transition is matched. The recovery payload can be collected in order during the same traversal. -/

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

namespace Station


theorem stock_eq (h : Coupled w rq p₀ slot) : slot.stock = p₀.1.1 := by
  rcases h with ⟨_,_,_,rfl⟩;rfl

theorem output_ok (b : Stage w rq) (h : Coupled w rq p₀ slot) :
    Step (device b) (protect w.H) (Coupled w rq) slot (desk w p₀) ∧
      paidStroke (w.granted p₀.1.1) p₀.2.2 p₀.1.2 = (outbound b slot).value.2 := by
  have u := result_sent b h
  cases t : sent b slot with
  | none =>
    rw [t,Parcel.Sent] at u
    simp only [desk,materialize,inspectB,u.1,outbound,t,Step]
    exact ⟨⟨by simp only [device,outbound,t],fun z => (input_ok b h z).1⟩,u.2⟩
  | some r =>
    rw [t,Parcel.Sent] at u
    obtain ⟨d,e,y⟩ := u
    have m := raw_ok (w:=w.granted p₀.1.1) h.1 e
    simp only [desk,materialize,inspectB,e,outbound,t,Step]
    refine ⟨⟨r.value.station slot.stock,by simp only [device,outbound,t],
      m,_,y.locker,?_⟩,y.record.symm⟩
    rw [Parcel.station,stock_eq h,y.gear,y.cold,y.pending]
    rfl

theorem emulates (b : Stage w rq) :
    Sim (desk w) (device b).driver (protect w.H) id (Coupled w rq) :=
  partner (local_desk w) (fun _ _ => rfl) (fun _ _ h => ⟨h.1,(output_ok b h).1⟩)

theorem marked (b : Stage w rq) (h : Coupled w rq p₀ slot) (e : Pulse I (Mail X I K)) :
    paidMark w (.send p₀ (relayPulse id e)) = mark b (.send slot e) :=
  (output_ok b h).2

theorem registered (b : Stage w rq) (h : Coupled w rq p₀ slot) (z : (Shipment I X K)) :
    paidMark w (.receive p₀ (protect w.H z)) = mark b (.receive slot z) :=
  (input_ok b h z).2


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

