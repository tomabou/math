import FastLDMI.Audit.DigitSteps.Correct
import FastLDMI.ReductionSplice

/-! # A common operation log for the two execution grammars -/

namespace FastLDMI.Whole
open Scaling.DigitSteps
set_option maxHeartbeats 230000

variable {A B C D E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}


/-- A unit event of the reduction code, or an event of the scaling
language. The only entries carrying nested clocks are digit calls with
a proof of the exact input, output and time of that call. -/
inductive Event (P : Scaling.Routines X S m) where
  | reduction (e : LDMI.Event)
  | scaling (b : Block P)

abbrev Tape (P : Scaling.Routines X S m) := List (Event P)

def Event.cost : Event P → ℕ
  | .reduction _ => 1
  | .scaling b => b.cost

def ticks (l : Tape P) := (l.map Event.cost).sum

def shell (P : Scaling.Routines X S m) (l : List LDMI.Event) : Tape P :=
  l.map Event.reduction

def inner (l : Log P) : Tape P := l.map Event.scaling

theorem append (l r : Tape P) : ticks (l ++ r) = ticks l + ticks r := by
  simp [ticks]

theorem shell_time (P : Scaling.Routines X S m) (l : List LDMI.Event) :
    ticks (shell P l) = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change 1 + ticks (shell P l) = l.length + 1
    rw [ih,Nat.add_comm]

theorem inner_time (l : Log P) :
    ticks (inner l) = Scaling.DigitSteps.ticks l := by
  simp [inner,ticks,Scaling.DigitSteps.ticks,Function.comp_def,Event.cost]

abbrev Route (P : Scaling.Routines X S m) (A B : Type) :=
  A → B → Tape P → Prop

def observe (r : Route P A B) : Splice.Relation A B :=
  fun x y t => ∃ l, r x y l ∧ ticks l = t

def Single (r : Route P A B) :=
  ∀ {x y z u v}, r x y u → r x z v → y = z ∧ u = v

/-- In a splice, the first move follows the preprocessor. The two
projections respectively retain the saved input and fetch the argument
to the middle routine. The second move enters that routine. On return
the two writes form a pair and the last move enters the postprocessor. -/
def join (a : List LDMI.Event) (b : Tape P) (c : List LDMI.Event) : Tape P :=
  shell P a ++ shell P [.move,.project,.project,.move] ++ b ++
    shell P [.write,.write,.move] ++ shell P c

theorem join_time (a : List LDMI.Event) (b : Tape P) (c : List LDMI.Event) :
    ticks (join a b c) = a.length + ticks b + c.length + 7 := by
  simp only [join,append,shell_time,List.length_cons,List.length_nil]
  omega

end FastLDMI.Whole
