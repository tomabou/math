import FastLDMI.Blocking.Pipe.Tier.LitePlacementBill

/-! The instruction ledger travels with the station state. A receive consumes exactly the directory whose current credit was exposed at the poll. -/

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

structure DeviceLedger (z : Device I P Q R) (names : R → Registry q) : Prop where
  send : ∀ s e r, (z.poll s).value = some (e,r) →
    Linear (names s) (names r) (z.poll s).cost
  take : ∀ s x, Linear (names s) (names (z.input s x).value) (z.input s x).cost

def deskNames (s : Station q I K) := s.locker.names

theorem charged_desk (b : Stage w rq) :
    DeviceLedger (Station.device b) deskNames := by
  constructor
  · intro s e r t
    cases x : Station.sent b s with
    | none => simp [Station.device,Station.outbound,x] at t
    | some y =>
      simp only [Station.device,Station.outbound,x] at t ⊢
      cases t
      have a := render_ok (Station.granted b s.stock) s.locker s.cold s.pending s.gear x
      exact Linear.add a (Nat.le_add_left ..)
  intro s x
  have a := deposit_ok s.locker s.cold s.pending w.T (protect w.H x) s.gear
  exact Linear.add a (Nat.le_add_left ..)

theorem transfer (z : Device I P Q R) (names : R → Registry q)
    (f : DeviceLedger z names) {e : Pulse I Q} (h : z.driver st = .give e r) :
    Covers (names st).credit (names r).credit (z.poll st).cost :=
  (f.send _ _ _ (Device.announce h)).covers

theorem receive (z : Device I P Q R) (names : R → Registry q)
    (f : DeviceLedger z names) (s : R) (x : P) :
    Covers (names s).credit (names (z.input s x).value).credit (z.input s x).cost :=
  (f.take _ _).covers


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

