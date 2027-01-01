import FastLDMI.Audit.Closures.Interval
import FastLDMI.Arms.Coordinates.Degree
import FastLDMI.Audit.Sites.Scatter

/-!
# The consecutive source positions of the arm reports

The sparse normal is updated on top of an arbitrary old array. The
runtime returns the scalar traversal, the list of marked positions
or the written array as appropriate. The formulas below compare these
to the list-based specifications at each access.
-/
namespace FastLDMI.Audit.Intervals
open MM Arms.Dag Arms.Coordinates
variable {V K A : Type} {n : ℕ}

def transfer (p : Measured A) := Result.mk p.result p.time

def degree (test : Fin n → Bool) :=
  over (Result.mk 0 (1+1+1)) (fun i y =>
    ⟨y + (if test i then 1 else 0),1+1+1+1+1+1+1⟩)

theorem degree_ok (test : Fin n → Bool) :
    degree test = transfer (count test (List.finRange n)) := by
  refine realize (fun l => transfer (count test l)) _ _ rfl ?_
  intro i l
  simp only [count,transfer,Result.mk.injEq,true_and,steps,List.length_cons,List.length_nil]
  omega

def choose (p : Fin n → V) (test : Fin n → Bool) :=
  over (Result.mk [] (1+1+1)) (fun i y =>
    if test i then ⟨p i :: y,1+1+1+1+1+1+1+1+1+1⟩ else ⟨y,1+1+1+1+1+1⟩)

theorem choose_ok (p : Fin n → V) (test : Fin n → Bool) :
    choose p test = transfer (collect p test (List.finRange n)) := by
  refine realize (fun l => transfer (collect p test l)) _ _ rfl ?_
  intro i l
  cases h : test i <;>
    simp only [collect,h,transfer,Result.mk.injEq,true_and,steps,List.length_cons,
      List.length_nil,if_true,if_false,Bool.false_eq_true] <;> omega

variable [DecidableEq V]
def write (old : V → K) (p : Fin n → V) (a : Fin n → K) :=
  over (Result.mk old (1+1+1)) (fun i y =>
    ⟨Function.update y (p i) (a i),1+1+1+1+1+1+1⟩)

theorem write_ok (old : V → K) (p : Fin n → V) (a : Fin n → K) :
    write old p a = transfer (Sites.writeNormal old p a (List.finRange n)) := by
  refine realize (fun l => transfer (Sites.writeNormal old p a l)) _ _ rfl ?_
  intro i l
  simp only [Sites.writeNormal,transfer,Result.mk.injEq,true_and,steps,
    List.length_cons,List.length_nil]
  omega

end FastLDMI.Audit.Intervals
