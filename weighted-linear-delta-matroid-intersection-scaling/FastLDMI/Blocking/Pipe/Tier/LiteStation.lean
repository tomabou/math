import FastLDMI.Blocking.Pipe.Tier.LiteRender

/-! A desk control step. The stock test is a read of the current receipt bit, and the grant expands the mutable table by at most three writes. The same execution emits a replay record before discarding its input state. -/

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


def granted (b : Stage w rq) (F : Finset I) : Stage (w.granted F) rq :=
  ⟨b.toLayout,b.level,b.bound,b.tile,b.suffix,b.flag⟩

def sent (b : Stage w rq) (s : Station rq I K) :=
  Parcel.render (granted b s.stock) s.locker s.cold s.pending s.gear

def outTime := localOps 16 14 6+callWith 5+3*formNode 3+2*push1

def outbound (b : Stage w rq) (s : Station rq I K) :
    Result (Output I (Mail X I K) (Station rq I K) × List (Stroke I X K)) :=
  match sent b s with
  | none => ⟨(none,[]),outTime⟩
  | some v =>
    let r := v.value
    ⟨(some (r.pulse,r.station s.stock),r.record),outTime+v.cost⟩

def inTime :=
  localOps 24 18 10 + 2*callWith 5+3*callWith 3+
    9*fetch1+3*store1+3*formNode 3+2*push1

def inbound (b : Stage w rq) (s : Station rq I K) (z : (Shipment I X K)) :
    Result (Station rq I K × List (Stroke I X K)) :=
  let x := protect w.H z
  let F := grant w.plan w.T s.stock x
  let y := Parcel.deposit w.T s.locker s.cold s.pending x s.gear
  ⟨(y.value.station F,y.value.record),inTime+y.cost⟩

def device (b : Stage w rq) : Device I (Shipment I X K) (Mail X I K) (Station rq I K) where
  poll s := ⟨(outbound b s).value.1,(outbound b s).cost⟩
  input s z := ⟨(inbound b s z).value.1,(inbound b s z).cost⟩

def mark (b : Stage w rq) : StageEvent I (Shipment I X K) (Mail X I K) (Station rq I K) → List (Stroke I X K)
  | .receive s z => (inbound b s z).value.2
  | .send s _ => (outbound b s).value.2

theorem rated (b : Stage w rq) :
    Device.Rated rq.interval rq.term (device b) := by
  have pos := rq.one
  constructor
  · intro s
    simp only [device,outbound]
    split
    · simp only [Device.permits,outTime,localOps];scalar_charges
    next v h =>
      have h₀ : Parcel.Fast v := Parcel.render_cost (granted b s.stock)
        s.locker s.cold s.pending s.gear v h
      have t := h₀.bound
      have n := Nat.mul_le_mul_right (10000*rq.term) (Flow.tick rq.interval v.value.pulse)
      have a : outTime ≤ 10000*rq.term := by unfold outTime localOps;scalar_charges
      rw [one_mul] at n
      simp only [Device.permits]
      refine (Nat.add_le_add (a.trans n) t).trans ?_
      rw [←Nat.mul_add,←Nat.add_mul]
  intro s z
  have v := Parcel.deposit_cost w.T s.locker s.cold s.pending (protect w.H z) s.gear
  simp only [device,inbound,inTime,localOps]
  scalar_charges


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

