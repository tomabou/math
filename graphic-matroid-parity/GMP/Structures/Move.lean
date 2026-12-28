import GMP.Time.Checked

/-!
# Derived ownership rules for tuple programs

A projection can be extracted while returning the remaining tuple
with that component consumed. Another projection may then be taken
from the remainder. Products of scalars can instead be saved without
consuming their source. Every rule below is proved by structural moves.
-/

namespace GMP.Cost.Move

variable {F X A Y B Z : Type}

theorem consume : Move F (fun x : X => ((),x)) :=
  comp (p := fun x : X => (x,())) (.save .unit (.lit .unit ())) .swap

theorem useLeft {p : X → A × Y} (h : Move F p) :
    Move F (fun x : X × B => (((p x.1).1,x.2),(p x.1).2)) := by
  exact .comp (.split h .arg) (.comp .assoc (.comp (.split .arg .swap) .unassoc))

theorem useRight {p : X → A × Y} (h : Move F p) :
    Move F (fun x : B × X => ((x.1,(p x.2).1),(p x.2).2)) :=
  .comp (.split .arg h) .unassoc

theorem gather {p : X → A × Y} {q : A → B × Z} (a : Move F p) (b : Move F q) :
    Move F (fun x => ((q (p x).1).1,(p x).2,(q (p x).1).2)) :=
  .comp a (.comp (useLeft b) .assoc)

theorem finish {p : X → A × Y} (h : Move F p) :
    Move F (fun x => (p x).2) := .comp h .snd

end GMP.Cost.Move
