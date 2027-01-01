import FastLDMI.Blocking.Pipe.Tier.LiteLockerBill

/-! Directory accounting for admission, proxy selection, and the stack-only instructions. -/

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
namespace Credit

theorem idle_ok (u : Locker q I K) (p : I → I) (c : X → Option I)
    (ps : (List (Option I))) (t : Chit I X K) : Post u (Parcel.idle p u c ps t) := by
  cases t with
  | item j f =>
    exact post_of u (packet_ok u j) rfl (by simp only [Parcel.idle];omega)
  | _ => exact Linear.noop ..

theorem deposit_ok (u : Locker q I K) (c : X → Option I) (ps : (List (Option I)))
    (T : Finset I) (z : (Shipment I X K)) (g : (Gear I X K)) :
    Post u (Parcel.deposit T u c ps z g) := by
  cases g with
  | idle => exact idle_ok ..
  | _ => exact Linear.noop ..

theorem choose_ok (u : Locker q I K) (p : (Duty I X K)) (c : X → Option I) (d : Machine I X) :
    Post u (Parcel.choose d u p c) := by
  simp only [Parcel.choose]
  split_ifs <;> exact Linear.noop ..

theorem walk_ok (w : Zone I X K) (u : Locker q I K) (p : (Duty I X K)) (c : X → Option I) (ps : (List (Option I)))
    (sk : Bool) (e : X) (a : Option X) (x : I → K) (h : (Hook I X K)) :
    Post u (Parcel.walk w u p c ps sk e a x h) := by
  simp only [Parcel.walk]
  split <;> exact Linear.noop ..

theorem pop_ok (u : Locker q I K) (p : (Duty I X K)) (c : X → Option I) (ps : (List (Option I))) (sk : Bool)
    (e : X) (h : (Hook I X K)) : Post u (Parcel.pop u p c ps sk e h) := by
  cases h with
  | stop => exact Linear.noop ..
  | tie a b _ => exact post_of u (combine_ok u a b) rfl (by simp only [Parcel.pop];omega)
  | resume a _ _ _ => exact post_of u (combine_ok u a e) rfl (by simp only [Parcel.pop];omega)

theorem confirm_ok (d : Machine I X) (u : Locker q I K) (p : (Duty I X K)) (c : X → Option I)
    (ps : (List (Option I))) (U : Finset I) : Post u (Parcel.confirm d u p c ps U) :=
  post_of u (combine_ok u p.scene.left (p.scene.right d)) rfl (by simp only [Parcel.confirm];omega)

theorem ascend_ok (w : Zone I X K) (u : Locker q I K) (c : X → Option I) (ps : (List (Option I)))
    (p : I → I) (U : Finset I) (l : (Trail I X K)) : Post u (Parcel.ascend w u c ps p U l) := by
  cases l with
  | stop | first => exact Linear.noop ..
  | second _ _ r _ _ => exact post_of u (refund_ok u r) rfl (by simp only [Parcel.ascend];omega)


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

