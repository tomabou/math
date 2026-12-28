import GMP.Press.Apply

/-!
# Two tapes with a common cell number

Only the printed upper thresholds go to the comparison service.
The other tape is the chronological list of physical positions.
-/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Panels.Commit GMP.Queries GMP.Near.Fixed GMP.Plugs
open GMP.Panels.FrozenChart

variable {W : Type} {ask : Plugs.Get W} {c d i q : ℕ}
  {a : Bool} {v : Plugs.Source W} {U : Plugs.Store} {g : Dispatch.Advance}
open Thresholds (Book)
variable {o : Kit W} {out : Axis.Tape} {K : Thresholds.Book}
  {r : Axis.Cell} {n : ℕ}


abbrev Volume (W : Type) := Thresholds.Book × Kit W × Axis.Tape

def store (z : (Thresholds.Book × Axis.Tape) × Axis.Cell × Anchor.Tuple 3) :
    Run (Thresholds.Book × Axis.Tape) :=
  Cost.bind (frame Cost.appendCell ((z.1.1.1,z.1.2,z.2.1),z.1.1.2,z.2.2)) fun a =>
    frame Cost.appendCell ((a.1.1,a.2),a.1.2)

theorem book_cell : Checked Bit (Cost.appendCell (Y := Anchor.Tuple 3)) :=
  .appendCell (.scalar (Anchor.tuple 3))

theorem tape_cell : Checked Bit (Cost.appendCell (Y := Axis.Cell)) :=
  .appendCell (.scalar Axis.scalar)

theorem store_checked : Checked Bit store := by
  certify_cost [book_cell,tape_cell]

def add (ask : Plugs.Get W) (z : Volume W × Dispatch.Advance) : Run (Volume W) :=
  Cost.bind (frame (column ask) (((z.1.1,z.1.2.2),z.2.1),z.1.2.1,z.2)) fun a =>
  let kit := a.2.1
  Cost.bind (sheetCode.run ((kit.1.1.1.1,a.1.2),a.2.2)) fun page =>
  let w := frame store (kit,a.1.1,a.2.2,page)
  ((w.1.2.1,w.1.1,w.1.2.2),w.2)

theorem add_checked (ask : Plugs.Get W) : Checked Bit (add ask) := by
  unfold add
  certify_cost [column_checked ask,sheetCode.check,store_checked]

def extend (K : Thresholds.Book) (page : Anchor.Tuple 3) :=
  (K.1,K.2.push page)

theorem add_eq (K : Thresholds.Book) (out : Axis.Tape)
    (run : (column ask (o,g)).1 = (o,r)) (dim : o.1.1.1.1 = n) :
    add ask ((K,o,out),g) =
      ((extend K (sheet ((n,g.1),r)),o,out.push r),
        (column ask (o,g)).2 + ((sheetCode.run ((n,g.1),r)).2 + 9 + 1) + 1) := by
  simp only [add,store,frame,Cost.bind,appendCell,run,dim,sheetCode.value,extend]

end GMP.Press
