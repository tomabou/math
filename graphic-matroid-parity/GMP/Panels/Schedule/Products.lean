import GMP.Panels.Schedule.Mirror

/-!
# Combining independent readers of a frozen archive

Each stage receives a view of the unchanged data. The newly allocated
buffer returned by a stage may instead be consumed by its successor.
-/

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode

variable {E X Y F : Type} [Field F] [DecidableEq F]
  {f : E → Run X} {g : E → Run Y} {h : X → Run Y}

def two (f : E → Run X) (g : E → Run Y) (e : E) : Run (X × Y) :=
  Cost.bind (f e) fun a => Cost.bind (g e) fun b => ret (a,b)

def consume (f : E → Run X) (h : X → Run Y) (e : E) : Run Y :=
  Cost.bind (f e) h

theorem two_checked (left : Checked F (fun e => keep e (f e)))
    (right : Checked F (fun e => keep e (g e))) :
    Checked F (fun e => keep e (two f g e)) := by
  have mv : Move F (fun z : X × E × Y => (z.2.1,z.1,z.2.2)) := by certify_cost
  have swap := Checked.input (Move.swap (X := E) (Y := X)) (Checked.frame right)
  exact Checked.pipe left (Checked.pipe swap (.value mv))

theorem consume_checked (first : Checked F (fun e => keep e (f e)))
    (next : Checked F h) :
    Checked F (fun e => keep e (consume f h e)) :=
  Checked.pipe first (.frame next)

theorem two_spec {e : E} {x : X} {y : Y} {a b : ℕ}
    (l : (f e).1 = x ∧ (f e).2 ≤ a) (r : (g e).1 = y ∧ (g e).2 ≤ b) :
    (two f g e).1 = (x,y) ∧ (two f g e).2 ≤ a+b+2 :=
  ⟨Prod.ext l.1 r.1,show (f e).2+((g e).2+0+1)+1 ≤ _ by omega⟩

theorem consume_spec {e : E} {x : X} {y : Y} {a b : ℕ}
    (l : (f e).1 = x ∧ (f e).2 ≤ a) (r : (h x).1 = y ∧ (h x).2 ≤ b) :
    (consume f h e).1 = y ∧ (consume f h e).2 ≤ a+b+1 := by
  simp only [consume,Cost.bind,l.1,r.1,true_and]
  omega

end GMP.Panels.Kernel

