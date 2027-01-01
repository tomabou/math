import FastLDMI.Execution.Wires.Retry

/-! # Exact operand sequences of initialization, header, comparison and next cap -/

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
variable (w : Session A U V X) (d : Data (Fin n) I) (x : A) (q : Cap) (y : A) (g : ℕ)

def introTape : Script (Demand.Arg A U V X) :=
  basic [.load,.load,.load,.load,.load,.load] ++ numeric (header d q) ++
    basic [.store,.store,.store,.store,.jump]

def checkTape : Script (Demand.Arg A U V X) :=
  basic [.load,.load] ++ numeric (success g)

theorem first_exact :
    (first w).Fires x (x,start.root,start.odd) Demand.startOps := rfl

theorem bounds_run :
    (bounds w d).run (x,q.root,q.odd) = some ((x,(header d q).value),introTape d q) := by
  simp only [bounds,Line.run,Option.bind_eq_bind,Option.bind_some,pure,mark,introTape,
    List.append_nil,List.nil_append,List.append_assoc]
  rfl

theorem guard_exact :
    (guard w).Fires ((x,q.root,q.odd),((header d q).value,y,g))
      (success g).value (checkTape g) := by
  simp only [guard,Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,pure,
    mark,checkTape,show basic (X := Demand.Arg A U V X) (List.map Marker.event []) = [] from rfl,
    List.append_nil,List.nil_append]
  rfl

theorem advance_exact :
    (advance w).Fires ((x,q.root,q.odd),((header d q).value,y,g))
      (y,(change d q g).value) (Demand.failOps d q g) := by
  simp only [advance,Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,pure,mark,
    Demand.failOps,List.append_nil,List.nil_append,List.append_assoc]
  rfl

theorem finish_exact :
    (finish w).Fires ((x,q.root,q.odd),((header d q).value,y,g))
      y Demand.successOps := rfl

theorem round_exact (l : Script (Demand.Arg A U V X)) :
    Loop.checked (introTape d q ++ l) (checkTape g) = Demand.one d q g l := by
  simp only [Demand.one,Loop.checked,introTape,checkTape,List.append_assoc]

end Retry

end
end FastLDMI.Wires
