import GMP.Time.Search.CanopyBase

/-!
# Direct-address powers of the parent map
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

abbrev Book := ℕ × Array ℕ
abbrev Store := Array Row × Book
abbrev Lift := Book × ℕ

def row (z : Store × ℕ) : Run Row := Cost.read z.1.1 z.2 empty

def jump (z : Book × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.mul z.2.1 z.1.1) fun a =>
  Cost.bind (Cost.add a z.2.2) fun m => Cost.read z.1.2 m 0

def advance (z : ℕ × Lift) : Run Lift :=
  Cost.bind (jump (z.2.1,z.2.2,z.1)) fun y =>
  Cost.bind (Cost.frame Cost.appendCell ((z.2.1.1,y),z.2.1.2,z.2.2)) fun w =>
  ret ((w.1.1,w.2),w.1.2)

def grow (z : Lift) : Run Book :=
  Cost.bind (Cost.loop z.1.1 (fun i s => advance (i,s)) z) fun q => ret q.1

def push (z : Store × Row) : Run Store :=
  Cost.bind (Cost.frame grow ((z.1.1,z.2),z.1.2,z.2.2.1.2)) fun v =>
  Cost.bind (Cost.frame Cost.appendCell (v.2,v.1)) fun w => ret (w.2,w.1)

theorem store_cell : Cost.Cell Bit Store :=
  .pair (.ref (.scalar row_scalar)) (.pair (.scalar .index) (.ref (.scalar .index)))
theorem row_expr : Expr Bit row := by certify_cost
theorem jump_expr : Expr Bit jump := by certify_cost
theorem advance_checked : Checked Bit advance := by
  certify_cost [jump_expr,show Checked Bit (Cost.appendCell (Y:=ℕ)) from .appendCell (.scalar .index)]
theorem grow_checked : Checked Bit grow := by certify_cost [advance_checked]
theorem push_checked : Checked Bit push := by
  certify_cost [grow_checked,show Checked Bit (Cost.appendCell (Y:=Row)) from .appendCell (.scalar row_scalar)]

structure Books (p : Tree) (h : ℕ) (b : Book) : Prop where
  height : b.1 = h
  size : b.2.size = p.count*h
  read : ∀ i < p.count, ∀ t < h, b.2[i*h+t]? = some (p.path i t)

structure Records (p : Tree) (h : ℕ) (s : Store) : Prop where
  closed : p.Closed
  size : s.1.size = p.count
  data : ∀ i < p.count, s.1[i]? = some (p.data i)
  powers : Books p h s.2

variable {p : Tree} {b : Book} {s : Store} {h i t : ℕ}

theorem Records.row (g : Records p h s) (u : i < p.count) :
    Canopy.row (s,i) = (p.data i,1) := by
  simp only [Canopy.row,Cost.read,g.data _ u,Option.getD_some]

theorem Books.jump (g : Books p h b) (u : i < p.count) (w : t < h) :
    Canopy.jump (b,i,t) = (p.path i t,5) := by
  simp only [Canopy.jump,Cost.bind,Cost.mul,g.height,Cost.add,Cost.read,g.read _ u _ w,Option.getD_some]

theorem advance_eq {v : ℕ} (r : jump (b,i,t) = (v,5)) :
    advance (t,b,i) = (((b.1,b.2.push i),v),11) := by
  simp only [advance,Cost.bind,r,Cost.frame,Cost.appendCell,ret]

end GMP.Search.Canopy

