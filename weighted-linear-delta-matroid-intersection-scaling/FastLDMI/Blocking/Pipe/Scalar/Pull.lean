import FastLDMI.Blocking.Pipe.Scalar.Sheet

/-! Pull one message from the preceding stage. An item stores its old record pointer and either the input pointer or the emitted pulse. The log queue allows sequential append and read. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
def Controller.driver (c : Controller w p) : Driver I P Q R :=
  materialize (fun a => (c.read a.1 a.2).value) (fun s => (c.look s).value)

theorem Controller.driver_eq (c : Controller w p) : c.driver = p := by
  funext s
  unfold driver materialize
  dsimp only
  rw [look_eq]
  unfold report
  cases h : p s with
  | need f =>
    change Act.need _ = _
    exact congrArg Act.need (funext (c.read_eq h))
  | give => rfl

namespace Control
def askInput := sendArgs 1 + test1 + 2*fetch1
def pollState := fetch1 + sendArgs 1 + test1
def logEvent := 3*store1 + push1 + store1
def inputThen := pollState + askInput + sendArgs 2 + logEvent + store1 + pass1
def outputThen := pollState + 2*fetch1 + logEvent + store1 + test1
def finalWait := pollState + askInput + store1 + returnArgs 1
end Control
open Control

def eventPrice (c : Controller w p) : StageEvent I P Q R → ℕ
  | .receive s x => (c.look s).cost + (c.read s x).cost + inputThen
  | .send s e => (c.look s).cost + outputThen +
      (if e.message.isSome then returnArgs 1 else pass1)

def closePrice (c : Controller w p) : Option R → ℕ
  | none => 0
  | some s => (c.look s).cost + finalWait

def linePrice (c : Controller w p) (log : List (StageEvent I P Q R) × Option R) :=
  (log.1.map (eventPrice c)).sum + closePrice c log.2

theorem event_allow (c : Controller w p) (z : StageEvent I P Q R) :
    eventPrice c z ≤ 120050*w.size := by
  have h := w.positive
  cases z with
  | receive s x =>
    have a := c.look_time s
    have b := c.read_time s x
    simp only [eventPrice]
    have u : inputThen ≤ 50 := by decide
    omega
  | send s e =>
    have a := c.look_time s
    have u : outputThen ≤ 48 := by decide
    have v : returnArgs 1 ≤ 2 := by decide
    have j : pass1 ≤ 2 := by decide
    simp only [eventPrice];split <;> omega

theorem close_allow (c : Controller w p) (z : Option R) :
    closePrice c z ≤ 120050*w.size := by
  cases z with
  | none => exact Nat.zero_le _
  | some s =>
    have h := w.positive
    have a := c.look_time s
    have u : finalWait ≤ 50 := by decide
    simp only [closePrice];omega

theorem Log.line_allow (c : Controller w p)
    (h : Log p s xs ys win bill events endAt) (u : w.size ≤ W) :
    linePrice c (events,endAt) ≤ (bill.ticks+1)*(120050*W) := by
  unfold linePrice
  have e : (events.map (eventPrice c)).sum ≤ events.length*(120050*w.size) := by
    clear h
    induction events with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm _ (120050*w.size)]
      exact Nat.add_le_add (event_allow c a) ih
  refine le_trans ?_ (Nat.mul_le_mul_left (bill.ticks+1) (Nat.mul_le_mul_left 120050 u))
  rw [← h.count,Nat.add_mul,one_mul]
  exact Nat.add_le_add e (close_allow c endAt)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
