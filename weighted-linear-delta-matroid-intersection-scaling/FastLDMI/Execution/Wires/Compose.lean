import FastLDMI.Execution.Wires.Line

/-! # Sequencing the same wires and concatenating their instruction listings -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Line
variable {x : A} {y : B} {z : C} {p : Line k A B} {u v : Script X}

theorem Fires.both {q : Line k A C} (a : p.Fires x y u) (b : q.Fires x z v) :
    (both p q).Fires x (y,z) (u ++ v) := by
  unfold Fires at *
  rw [run,a,b]
  rfl

theorem Fires.seq {q : Line k B C} (a : p.Fires x y u) (b : q.Fires y z v) :
    (seq p q).Fires x z (u ++ v) := by
  unfold Fires at *
  rw [run,a]
  change (do
    let (w,t) ← q.run y
    return (w,u ++ t)) = _
  rw [b]
  rfl

theorem Fires.frame (a : p.Fires x y u) (l r : List Marker) :
    (frame l p r).Fires x y (mark l ++ u ++ mark r) := by
  unfold Fires at *
  rw [run,a]
  rfl

theorem fires_domain {o : Option A} :
    (Line.domain (k := k)).Fires o x u ↔ o = some x ∧ u = [] := by
  cases o <;> simp [Fires,run,eq_comm]

theorem fires_call {t : Port k A B} :
    (Line.call t).Fires x y u ↔ y = (t.issue x).1 ∧ u = input (t.key x) := by
  simp [Fires,run,Port.issue,eq_comm]

end Line

end
end FastLDMI.Wires
