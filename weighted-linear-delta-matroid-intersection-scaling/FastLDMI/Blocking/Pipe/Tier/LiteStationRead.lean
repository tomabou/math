import FastLDMI.Blocking.Pipe.Tier.LiteStation

/-! A physical receipt step preserves the compressed state and reproduces the desk record, including ignored and malformed trial input. -/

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


theorem input_ok (b : Stage w rq) (h : Coupled w rq p₀ slot) (z : (Shipment I X K)) :
    Coupled w rq (acquire w.plan w.T p₀ (protect w.H z)) (inbound b slot z).value.1 ∧
      takeIn p₀.1.2 (protect w.H z).1 = (inbound b slot z).value.2 := by
  rcases h with ⟨g,u,h,rfl⟩
  let y := protect w.H z
  have t := Parcel.deposit_ok w (qualified w.H z) h p₀.2.1 p₀.2.2
  let r := (Parcel.deposit w.T u p₀.2.1 p₀.2.2 y (Gear.pack w.H p₀.1.2)).value
  refine ⟨⟨take_ok g (qualified w.H z),_,t.locker,?_⟩,t.record.symm⟩
  unfold Parcel.Deposits at t
  change r.station (grant w.plan w.T p₀.1.1 y) = _
  rw [Parcel.station]
  change Parcel.Same w.H r _ _ _ at t
  rw [t.gear,t.cold,t.pending]
  rfl

theorem result_sent (b : Stage w rq) (h : Coupled w rq p₀ slot) :
    Parcel.Sent (w.granted p₀.1.1) p₀.2.1 p₀.2.2 p₀.1.2 (sent b slot) := by
  rcases h with ⟨g,u,k,rfl⟩
  exact Parcel.render_ok (granted b p₀.1.1) k g _ _


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

