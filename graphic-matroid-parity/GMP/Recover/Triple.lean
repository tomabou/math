import GMP.Recover.Correction

/-!
# A scalar implementation of original-coordinate tests

The only access to the directory is a read-only projection. All three
contacts thread one owned state. They may rebalance its data structures.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Near.Fixed

variable {S : Type} {f : S → Directory} (v : View Bit f) (E : Entry S)

def pick (f : S → Directory) (z : S × Link) : Run Route :=
  routeCode.run (f z.1,z.2.2.1,z.2.2.2.1.2)

include v in
theorem pick_expr : Expr Bit (pick f) :=
  Expr.input (q := routeCode.run) (p := fun z : S × Link => (f z.1,z.2.2.1,z.2.2.2.1.2))
    (.pair (.comp (p := fun z : S × Link => z.1) (q := f) (.fst .arg) v) (.pair (.fst (.snd (.snd .arg)))
    (.snd (.fst (.snd (.snd (.snd .arg))))))) routeCode.check

def triple (f : S → Directory) (z : S × Link) : Run (S × Bit) :=
  Cost.bind (pick f z) fun p =>
  Cost.bind (frame (probe E) ((z.2,p),z)) fun x =>
  let l := x.1.1
  Cost.bind (frame (probe E) ((x.1,x.2.2),x.2.1,l.1,l.2.1,(false,x.1.2.1),l.2.2.2)) fun y =>
  let l := y.1.1.1
  Cost.bind (frame (probe E) ((y.1.2,y.2.2),y.2.1,l.1,l.2.1,(false,y.1.1.2.2),l.2.2.2)) fun w =>
  Cost.bind (fadd w.1.1 w.1.2) fun a =>
  Cost.bind (fadd a w.2.2) fun c =>
  ret (w.2.1,c)

include v in
theorem triple_checked : Checked Bit (triple E f) := by
  certify_cost [pick_expr v,
    Checked.frame (W := Link × Route) (probe_checked E),
    Checked.frame (W := (Link × Route) × Bit) (probe_checked E),
    Checked.frame (W := Bit × Bit) (probe_checked E)]

def corrected (v : View Bit f) (E : Entry S) : Entry S :=
  ⟨E.full,triple E f,triple_checked v E⟩

theorem triple_eq (s : S) (d : ℕ) (b : Bool) (x i : Spot) (f : S → Directory) :
    let q := pick f (s,d,b,x,i)
    let a := probe E (s,d,b,x,i)
    let c := probe E (a.1.1,d,b,(false,q.1.1),i)
    let w := probe E (c.1.1,d,b,(false,q.1.2),i)
    triple E f (s,d,b,x,i) =
      ((w.1.1,a.1.2+c.1.2+w.1.2),q.2+(a.2+(c.2+(w.2+4+1)+1)+1)+1) := by
  rfl

def oriented (A : Routine Bit (S × Commit.Cell) (S × Bit)) : Entry S :=
  ⟨A,fun z => Cost.bind (contact z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    fun c => A.run (z.1,c),by unfold contact; certify_cost [A.checked]⟩

end GMP.Panels.Commit

