import FastLDMI.Execution.Wires.Driver

/-! # From the returned question to the concrete reply

There are five calls and a decode. The solver's argument comes from
the successful decoder. The last call receives the questioner's
original state and the actual output of the solver. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Retry
open Subcalls.Trial
variable (w : Session A U V X)

def query : Line (Demand.read w) (Session.Input A) U :=
  .frame [] (.call (.ask w)) [.jump]

def unpack : Line (Demand.read w) U V :=
  .seq (.frame [] (.call (.prepare w)) [.store,.tag,.branch,.load]) .domain

def solve : Line (Demand.read w) V X :=
  .seq (.frame [] (.call (.ref w)) [.jump])
    (.frame [] (.call (.solve w)) [.jump,.jump])

def request : Line (Demand.read w) (Session.Input A) (A × ℕ) :=
  .seq (.both .fst (.seq (query w) (.seq (unpack w) (solve w)))) (.call (.reply w))

theorem unpack_run (u : U) :
    (unpack w).run u = (w.route.prepare u).val.map fun v =>
        (v,input (.prepare u) ++ basic [.store,.tag,.branch,.load]) := by
  simp only [unpack,Line.run,Option.bind_eq_bind,Option.bind_some,pure,Port.issue,Port.key]
  change (do
    let (x,t) ← (w.route.prepare u).val.map fun v => (v,([] : Script (Demand.Arg A U V X)))
    return (x,(mark [] ++ input (X := Demand.Arg A U V X) (Demand.Arg.prepare u) ++ mark [.store,.tag,.branch,.load]) ++ t)) = _
  cases (w.route.prepare u).val <;> rfl

theorem query_run (z : Session.Input A) :
    (query w).run z = some ((w.ask z.1 z.2).val,input (.ask z.1 z.2) ++ basic [.jump]) := rfl

theorem request_run (z : Session.Input A) :
    (request w).run z =
      (w.route.prepare (w.ask z.1 z.2).val).val.map fun v =>
        ((w.respond z.1 (w.route.search v).val).val,Demand.response w z v) := by
  simp only [request,query_run,Line.run,Option.bind_eq_bind,Option.bind_some,pure,unpack_run,
    Port.issue,Port.key]
  generalize (w.route.prepare (w.ask z.1 z.2).val).val = o
  cases o <;> rfl

end Retry

end
end FastLDMI.Wires
