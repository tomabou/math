import FastLDMI.Execution.Number.Dispatch
import FastLDMI.Numeric.Dispatch.Driver

/-! # Numerical instructions and actual physical command executions -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}


/-- The physical part of an operation record carries the command, full
input, returned state and a derivation of exactly the indicated duration. -/
structure Command (E : Engine t m I K X) where
  source : Node t m X
  request : Request (Fin t) (Fin m)
  result : X
  ticks : ℕ
  run : E.call source request result ticks

inductive Item (E : Engine t m I K X) where
  | instruction (step : Steps.Event)
  | command (action : Command E)

abbrev Log (E : Engine t m I K X) := List (Item E)

def Item.cost : Item E → Clock
  | .instruction _ => ⟨1,0⟩
  | .command c => ⟨0,c.ticks⟩

def tally : Log E → Clock
  | [] => ⟨0,0⟩
  | i::l => i.cost + tally l

def instructions (E : Engine t m I K X) (steps : List Steps.Event) : Log E :=
  steps.map Item.instruction

def operations (E : Engine t m I K X) (e : Steps.Evaluation A) : Log E :=
  instructions E e.events

def reads (n : ℕ) := List.replicate n Steps.Event.load
def writes (n : ℕ) := List.replicate n Steps.Event.store

/-- The command site reads the tree, page, request tag and arguments.
It writes the tag, arguments and two input pairs, dispatches, receives
the result and writes one reference. -/
def issue {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) : Log E :=
  instructions E (reads (3+Clock.arity q) ++ writes (5+Clock.arity q) ++ [.tag,.branch]) ++
    [.command ⟨x,q,s,n,r⟩,.instruction .store]

theorem clock_eq {a b : Clock} (h : a.basic = b.basic)
    (g : a.physical = b.physical) : a = b := by
  cases a
  cases b
  exact congrArg₂ Clock.mk h g

theorem clock_assoc (a b c : Clock) : (a + b) + c = a + (b + c) := by
  apply clock_eq <;> simp only [Clock.add_basic,Clock.add_physical,Nat.add_assoc]

theorem tally_append (a b : Log E) : tally (a ++ b) = tally a + tally b := by
  induction a with
  | nil =>
    rw [List.nil_append,tally]
    apply clock_eq <;> simp
  | cons _ _ h => rw [List.cons_append,tally,tally,h,clock_assoc]

theorem tally_instructions (E : Engine t m I K X) (l : List Steps.Event) :
    tally (instructions E l) = ⟨l.length,0⟩ := by
  induction l with
  | nil => rfl
  | cons i l h =>
    change Clock.mk 1 0 + tally (instructions E l) = _
    rw [h]
    apply clock_eq <;> simp [Nat.add_comm]

theorem tally_operations (E : Engine t m I K X) (e : Steps.Evaluation A) :
    tally (operations E e) = Clock.value e.numberValue := tally_instructions E e.events

theorem tally_issue {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) : tally (issue r) = Clock.call q n := by
  rw [issue,tally_append,tally_instructions]
  apply clock_eq <;> simp [reads,writes,tally,Item.cost,Clock.call]
  omega

end FastLDMI.CallTree
