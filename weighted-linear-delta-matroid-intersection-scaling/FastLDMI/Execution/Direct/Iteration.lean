import FastLDMI.Execution.Direct.Exact
import FastLDMI.Execution.Wires.Loop

/-! # Every visit to a scalar test or a loop executes the erased syntax -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires.Direct
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

structure Cycle (k : X → CallTree.Payment) (S H B : Type) where
  step : Net k S H
  test : Net k (S × H) Bool
  again : Bool
  advance : Net k (S × H) S
  finish : Net k (S × H) B

namespace Cycle

inductive Runs (c : Cycle k S H B) : S → B → Script X → Prop where
  | done {s h y a b t}
      (step : c.step.Runs s h a)
      (test : c.test.Runs (s,h) (!c.again) b)
      (out : c.finish.Runs (s,h) y t) : Runs c s y (Loop.checked a b ++ t)
  | more {s h z y a b u t}
      (step : c.step.Runs s h a)
      (test : c.test.Runs (s,h) c.again b)
      (next : c.advance.Runs (s,h) z u)
      (tail : Runs c z y t) : Runs c s y (Loop.checked a b ++ u ++ t)

end Cycle

def strip (c : Loop k S H B) : Cycle k S H B :=
  ⟨erase c.step,erase c.test,c.again,erase c.advance,erase c.finish⟩

theorem exact_cycle {c : Loop k S H B} {x : S} {y : B} {l : Script X} :
    (strip c).Runs x y l ↔ c.Runs x y l := by
  constructor
  · intro d
    induction d with
    | done a b f =>
      exact .done ((exact_line c.step _ _ _).mp a) ((exact_line c.test _ _ _).mp b)
        ((exact_line c.finish _ _ _).mp f)
    | more a b g _ ih =>
      exact .more ((exact_line c.step _ _ _).mp a) ((exact_line c.test _ _ _).mp b)
        ((exact_line c.advance _ _ _).mp g) ih
  · intro d
    induction d with
    | done a b f =>
      exact .done ((exact_line c.step _ _ _).mpr a) ((exact_line c.test _ _ _).mpr b)
        ((exact_line c.finish _ _ _).mpr f)
    | more a b g _ ih =>
      exact .more ((exact_line c.step _ _ _).mpr a) ((exact_line c.test _ _ _).mpr b)
        ((exact_line c.advance _ _ _).mpr g) ih

end
end FastLDMI.Wires.Direct
