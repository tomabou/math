import FastLDMI.Execution.Wires.Resize

/-! # Reading measured results and fixing the price of each page action -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Resize
open Subcalls.Pages

variable (w : Pages A B C) (R D s p : ℕ) (y : B)

theorem first_exact (a : A × ℕ) :
    (first w).Fires a ((width a.2).value,(w.boot a).val) (Page.initial a) := by
  simp only [first,Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,
    pure,mark,Port.issue,Port.key,Page.initial,List.nil_append,
    List.append_assoc]
  rfl

def growth : Script (Page.Arg A B) :=
  basic [.load,.load] ++ numeric (increase R s) ++ basic [.store,.store,.jump] ++
    input (.expand y (increase R s).value)

def comparison (q : ℕ) : Script (Page.Arg A B) :=
  basic [.load,.load,.load,.load,.load] ++ numeric (decideNext R D p q)

theorem expand_exact :
    (expand w R).Fires (s,y,p) ((increase R s).value,(w.walk R s y).val)
      (growth R s y) := by
  simp only [expand,Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,pure,
    mark,Port.issue,Port.key,growth,List.append_nil,List.nil_append,List.append_assoc]
  rfl

theorem guard_exact (v : B) (s' q : ℕ) :
    (guard w R D).Fires ((s,y,p),(s',v,q)) (decideNext R D p q).value
      (comparison R D p q) := by
  simp only [guard,Line.Fires,Line.run,Option.bind_eq_bind,Option.bind_some,pure,
    mark,comparison,show basic (X := Page.Arg A B) (List.map Marker.event []) = [] from rfl,
    List.append_nil]
  rfl

theorem advance_exact (v : B) (s' q : ℕ) :
    (advance w).Fires ((s,y,p),(s',v,q)) (s',v,q) Page.repeatStep := by
  rfl

theorem finish_exact (v : B) (s' q : ℕ) :
    (finish w).Fires ((s,y,p),(s',v,q)) (w.flush s p v).val (Page.commit s p v) := by
  rfl

theorem attempt_exact :
    Page.attempt w R D s p y = Loop.checked (growth R s y)
      (comparison R D p (w.walk R s y).val.2) := by
  simp only [Page.attempt,Loop.checked,growth,comparison,List.append_assoc]
end Resize

end
end FastLDMI.Wires
