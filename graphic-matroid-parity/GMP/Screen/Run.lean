import GMP.Greedy
import GMP.Execution.Scalar

/-!
# Executable saturation test

A greedy forest that reaches the absolute cardinality bound is an
optimum. This optional prefix can be run without instantiating any
local lookup tables. We write it directly in the syntax used by
the main theorem, count every scalar access, and use its exact trace
when prefixing any general solver.

The run lemmas below allow calculation with both projections of the
actual scalar evaluation. They introduce no cost annotations.
-/

namespace GMP.Screen

open GMP.Execution GMP.Execution.ScalarTrace
open GMP.Cost

abbrev K := ZMod 2
abbrev V := ReadView K
abbrev T := ScalarTerm K
abbrev P := Code K
abbrev M := Transfer K

variable {X Y Z W : Type}

def val (t : T X Y) (x : X) := erase (t.eval x)
def run (p : P X Y) (x : X) := erase (p.eval x)

theorem val_bind (s : T X Y) (t : T (X × Y) Z) (x : X) :
    val (.bind s t) x = Cost.bind (val s x) (fun y => val t (x,y)) :=
  erase_join _ _

theorem val_input (v : V X Y) (t : T Y Z) (x : X) :
    val (.input v t) x = val t (v.run x) := rfl

theorem run_value (a : M X Y) (x : X) : run (.value a) x = ret (a.run x) := rfl

theorem run_input (a : M X Y) (p : P Y Z) (x : X) :
    run (.input a p) x = run p (a.run x) := rfl

theorem run_output (p : P X Y) (a : M Y Z) (x : X) :
    run (.output p a) x = (a.run (run p x).1,(run p x).2) := rfl

theorem run_frame (p : P X Y) (x : W × X) :
    run (.frame p) x = ((x.1,(run p x.2).1),(run p x.2).2) := rfl

theorem run_observe (t : T X Y) (x : X) :
    run (.observe t) x = val t x := rfl

theorem run_pipe (p : P X Y) (q : P Y Z) (x : X) :
    run (.pipe p q) x = Cost.bind (run p x) (run q) :=
  erase_join _ _

theorem run_bind (t : T X Y) (p : P (X × Y) Z) (x : X) :
    run (.bind t p) x = Cost.bind (val t x) (fun y => run p (x,y)) :=
  erase_join _ _

theorem run_branch (t : T X Bool) (p q : P X Y) (x : X) :
    run (.branch t p q) x =
      Cost.branch (val t x) (fun _ => run p x) (fun _ => run q x) :=
  erase_choose _ _ _

theorem run_loop (n : V X ℕ) (p : P (ℕ × X) X) (x : X) :
    run (.loop n p) x = Cost.loop (n.run x) (fun j y => run p (j,y)) x :=
  repeat_eq _ _ _ _

theorem run_stop (n : V X ℕ) (p : P (ℕ × X) (X × Bool)) (x : X) :
    run (.untilFlag n p) x = Cost.repeatUntil (n.run x) (fun j y => run p (j,y)) x :=
  stop_eq _ _ _ _

def number (n : ℕ) : V X ℕ := .lit .index n
def flag (b : Bool) : V X Bool := .lit .bit b

def carryLeft : M (X × Y × Z) (Y × X × Z) :=
  .comp .unassoc (.comp (.split .swap .arg) .assoc)

def carryRight : M ((X × Y) × Z) ((X × Z) × Y) :=
  .comp .assoc (.comp (.split .arg .swap) .unassoc)

end GMP.Screen
