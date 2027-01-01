import FastLDMI.Blocking.Pipe.Tier.LiteExact

/-! Pull replay traverses certified controller events in order. The charge for an event includes the cursor, transfer, and stream append. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

def Controller.driver (c : Controller L₀ W₀ p) : Driver I P Q R :=
  materialize (fun a => (c.read a.1 a.2).value) (fun s => (c.look s).value)

theorem Controller.driver_eq (c : Controller L₀ W₀ p) : c.driver = p := by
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

/-- The extra stores and branch tests allow a stage to forward a
precomputed mark to an ordered buffer and later expose that buffer. -/
def watchPrice := 2*test1 + 6*fetch1 + 2*push1 + 6*store1 + 2*pass1

def eventPrice (c : Controller L₀ W₀ p) : StageEvent I P Q R → ℕ
  | .receive s x => (c.look s).cost + (c.read s x).cost + inputThen + watchPrice
  | .send s e => (c.look s).cost + outputThen +
      (if e.message.isSome then returnArgs 1 else pass1) + watchPrice

def closePrice (c : Controller L₀ W₀ p) : Option R → ℕ
  | none => 0
  | some s => (c.look s).cost + finalWait

def linePrice (c : Controller L₀ W₀ p) (log : List (StageEvent I P Q R) × Option R) :=
  (log.1.map (eventPrice c)).sum + closePrice c log.2

theorem input_rate (c : Controller L₀ W₀ p) (a : p s = .need g) (x : P) :
    eventPrice c (.receive s x) ≤ 120000*W₀+100 := by
  have u := c.poll_cost a
  have v := c.read_cost s x
  simp only [eventPrice]
  have : inputThen + watchPrice ≤ 100 := by decide
  omega

theorem send_rate (c : Controller L₀ W₀ p) (a : p s = .give e₀ r) :
    eventPrice c (.send s e₀) ≤ units L₀ e₀.bill*(120000*W₀+100) := by
  have u := c.send_cost a
  have k := tick L₀ e₀
  have h : outputThen + returnArgs 1 + watchPrice ≤ 100 := by decide
  have j : outputThen + pass1 + watchPrice ≤ 100 := by decide
  rw [Nat.mul_add,Nat.mul_left_comm]
  rw [Nat.mul_left_comm] at u
  simp only [eventPrice];split <;> omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

