import FastLDMI.Execution.Subcall.Tape
import FastLDMI.Audit.CallTree.Ledger

/-! # Scalar controls and the concrete operands of one subprogram -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- A command carries either one scalar event or the input needed by
the selected subprogram. No field for a reply or a running time. -/
inductive Command (X : Type) where
  | unit (e : Steps.Event)
  | feed (x : X)

abbrev Script (X : Type) := List (Command X)

def basic (w : List Steps.Event) : Script X := w.map Command.unit
def input (x : X) : Script X := [.feed x]
def numeric (z : Steps.Evaluation A) : Script X := basic z.events

def observe (k : X → CallTree.Payment) : Command X → Item
  | .unit e => .unit e
  | .feed x => .expr (k x).2

def project (k : X → CallTree.Payment) (l : Script X) : Tape := l.map (observe k)

variable (k : X → CallTree.Payment)

theorem project_append (l r : Script X) :
    project k (l ++ r) = project k l ++ project k r := List.map_append

theorem project_basic (l : List Steps.Event) : project k (basic l) = units l := by
  rw [project,basic,List.map_map]
  rfl

theorem project_numeric (a : Steps.Evaluation A) :
    project k (numeric a) = number a := project_basic k _

theorem project_input (x : X) : project k (input x) = Subcalls.eval (k x).2 := rfl

structure Body (A B : Type) where
  Arg : Type
  act : Arg → CallTree.Payment
  run : A → B → Script Arg → Prop

structure Covers (b : Body A B) (r : Routine A B) : Prop where
  forward : ∀ ⦃x y l⦄, b.run x y l → r x y (project b.act l)
  backward : ∀ ⦃x y t⦄, r x y t → ∃ l, b.run x y l ∧ project b.act l = t
  single : ∀ ⦃x y z l k⦄, b.run x y l → b.run x z k → y = z ∧ l = k

end
end FastLDMI.Listing
