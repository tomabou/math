import FastLDMI.Execution.Wires.Build

/-! # Prices from unit instructions and the actual operands

The program and the input supply the primitive expressions. Only
the emitted log is priced here. The interpreter has no integer clock
argument, including in the loop, the decode and the prefix rule. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

def charge (a : X → CallTree.Payment) : Command X → ℕ
  | .unit _ => 1
  | .feed x => (a x).2.time

def cost (a : X → CallTree.Payment) (l : Script X) : ℕ := (l.map (charge a)).sum

theorem projected (a : X → CallTree.Payment) (u : Script X) :
    cost a u = elapsed (project a u) := by
  have h : Item.ticks ∘ observe a = charge a := by
    funext x
    cases x <;> rfl
  rw [cost,elapsed,project,List.map_map,h]

theorem split (a : X → CallTree.Payment) (l r : Script X) :
    cost a (l ++ r) = cost a l + cost a r := by
  simp only [cost,List.map_append,List.sum_append]

theorem frame_cost (l r : List Marker) (v : Script X) :
    cost k (mark l ++ v ++ mark r) = l.length + cost k v + r.length := by
  rw [split,split]
  simp only [mark,projected,project_basic,count_units,List.length_map]

theorem call_cost (p : Port k A B) (x : A) :
    cost k (p.issue x).2 = (k (p.key x)).2.time := by
  rw [projected,(p.issue_exact x).2,count_eval]

theorem primitive_cost {f : A → B} (p : Machine.Prog f) (x : A) :
    cost k (numeric (Steps.runProg p x)) = p.time x := by
  rw [projected,numeric,project_basic,count_units]
  exact (Steps.prog_exact p x).2

theorem saved_cost (p : Pulse U) (l : Script X) :
    cost (dispatch p k) (prepend l) = p.time + 1 + cost k l := by
  have h : charge (dispatch p k) ∘ later = charge k := by
    funext x
    cases x <;> rfl
  simp only [cost,prepend,List.map_cons,List.sum_cons,List.map_map,h,Nat.add_assoc]
  rfl

theorem checked_cost (a b : Script X) :
    cost k (Loop.checked a b) = cost k a + cost k b + 1 := by
  rw [Loop.checked,split,split]
  rfl

theorem exact_cost {op : Scaling.Task A B} (s : Translation op) (x : A) (y : B) (t : ℕ) :
    op x y t ↔ ∃ l, (build s.code).Runs x y l ∧ t = cost (compile s.code).act l := by
  simp only [build_exact,projected]
  exact Listing.exact s x y t

end
end FastLDMI.Wires
