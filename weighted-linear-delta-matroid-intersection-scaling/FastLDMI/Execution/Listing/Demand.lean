import FastLDMI.Execution.Listing.Operand
import FastLDMI.Execution.Subcall.Attempt

/-! # Inputs to decoding and search use the actual question and decoded value -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Demand
open Subcalls.Session

inductive Arg (A U V X : Type) where
  | ask (x : A) (bounds : ℕ × ℕ)
  | prepare (u : U)
  | ref (v : V)
  | solve (v : V)
  | reply (x : A) (p : X)

variable (w : Subcalls.Session A U V X)

def read : Arg A U V X → CallTree.Payment
  | .ask a bounds => ⟨_,w.ask a bounds⟩
  | .prepare u => ⟨_,w.route.prepare u⟩
  | .ref v => ⟨_,Pulse.ref v⟩
  | .solve v => ⟨_,w.route.search v⟩
  | .reply a p => ⟨_,w.respond a p⟩

def inner (u : U) (v : V) : Script (Arg A U V X) :=
  input (.prepare u) ++ basic [.store,.tag,.branch,.load] ++
  input (.ref v) ++ basic [.jump] ++ input (.solve v) ++ basic [.jump]

def response (z : Input A) (v : V) : Script (Arg A U V X) :=
  let u := (w.ask z.1 z.2).val
  let p := (w.route.search v).val
  input (.ask z.1 z.2) ++ basic [.jump] ++ inner u v ++
    basic [.jump] ++ input (.reply z.1 p)

theorem inner_eq (u : U) (v : V) :
    project (read w) (inner u v) = w.route.tape u v := by
  simp only [inner,project_append,project_basic,project_input]
  rfl

theorem response_eq (z : Input A) (v : V) :
    project (read w) (response w z v) =
    w.tape z (w.route.search v).val (w.route.tape (w.ask z.1 z.2).val v) := by
  simp only [response,project_append,project_basic,project_input,inner_eq]
  rfl

def Answered (z : Input A) (y : A × ℕ) (l : Script (Arg A U V X)) :=
  ∃ v, (w.route.prepare (w.ask z.1 z.2).val).val = some v ∧
    y = (w.respond z.1 (w.route.search v).val).val ∧ l = response w z v

end Demand

end
end FastLDMI.Listing
