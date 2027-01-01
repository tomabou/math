import FastLDMI.Blocking.Pipe.Tier.LiteDriverBill

/-! A front activity either preserves the directory unchanged or performs one fuse. Every raw color request is marked on the corresponding pulse. -/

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

def Broadcast (z : Registry q)
    (r : Result (Output I (Shipment I X K) (Sensor q I K))) :=
  ∀ e s, r.value = some (e,s) →
    Linear z s.gate r.cost ∧ ∀ x ∈ e.message, x.2 = e.column

theorem broadcast (w : Zone I X K) (p : I → I) (z : Registry q) (g : Cue I X K) :
    Broadcast z (Sensor.process w p z g) := by
  intro e s h
  cases g with
  | idle => contradiction
  | notify j =>
    simp only [Sensor.process,Sensor.notify] at h ⊢
    split at h
    next t =>
      cases h
      exact ⟨Linear.noop ..,by simp [Sensor.alert]⟩
    next t =>
      cases h
      simp only [t,if_false]
      exact ⟨(Linear.fuse z j.a j.b).add (by omega),by simp [Sensor.alert]⟩
  | root x y =>
    simp only [Sensor.process,Sensor.root] at h
    split at h <;> cases h <;> exact ⟨Linear.noop ..,by simp [Sensor.alert]⟩
  | look l a =>
    simp only [Sensor.process,Sensor.look] at h
    split at h <;> cases h <;> exact ⟨Linear.noop ..,by simp [Sensor.alert]⟩
  | back a h₀ =>
    cases h₀ <;> cases h <;> exact ⟨Linear.noop ..,by simp [pause]⟩

theorem charged_sensor (w : Zone I X K) (q : Room w.plan.slot) :
    DeviceLedger (Sensor.device w q) Sensor.gate where
  send := fun s e r h =>
    Linear.add (broadcast w s.color s.gate s.task e r h).1 (Nat.le_add_left ..)
  take := fun _ _ => Linear.noop ..

theorem raw_paid {s r : Sensor rq I K} {e : Pulse I (Shipment I X K)}
    (h : (Sensor.device w rq).driver s = .give e r)
    (l : cell ∈ e.message) :
    Station.Pledged (e.bill.stock C) cell.2 := by
  have q := (broadcast w s.color s.gate s.task e r (Device.announce h)).2 _ l
  rw [q,←Station.expand_billed]
  exact Station.from_register _ _

theorem sensor_start (q : Room d) (H : Finset I) (p : I → I) (K : Type) :
    (Sensor.start q H p K).value.gate.credit = 0 :=
  (Registry.create_ok q _ _).2.2.1


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

