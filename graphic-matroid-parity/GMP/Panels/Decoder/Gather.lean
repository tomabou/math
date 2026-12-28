import GMP.Panels.Decoder.InputMarks

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

open GMP.Cost GMP.Structures.Generation


abbrev Gathered := Data × Geometry × Array Bit

def gather (q : (ℕ × ℕ) × Data) : Run Gathered :=
  Cost.bind (Cost.size q.2.2.2) fun p =>
  Cost.bind (Cost.mul 2 p) fun d =>
  Cost.bind (frame (fill basisAt false) ((q.1,d,q.2.1.2,q.2.2.1),d,q.2.1.1,q.2.2.2)) fun z =>
  Cost.bind (frame (fill ranksAt (0,0))
    (((z.1.2.1,z.1.1.2),(z.2.1.1,z.2.2),z.1.2.2.2),
     z.1.2.1,(z.1.1.1,z.1.2.2.1),z.2.1.2)) fun w =>
  let u := frame (fill outsideAt 0)
    ((w.1.1.1,(w.1.2.1.1,w.2.1.1.2),w.1.2.1.2,w.2.2),w.1.1.1,w.1.1.2,w.1.2.2,w.2.1.2)
  (((u.1.1.2.1,u.1.2.1.2),((u.1.2.1.2.1.2.1,u.1.1.1),u.1.1.2.2),u.1.2.2),u.2)

theorem gather_checked : Checked Bit gather := by
  certify_cost [basisAt_checked,ranksAt_checked,outsideAt_checked]

def realPart (q : (ℕ × ℕ) × Data) : Run (Data × Array Bit) :=
  Cost.bind (gather q) (frame Decoder.solve)

theorem realPart_checked : Checked Bit realPart :=
  .pipe gather_checked (.frame solve_checked)

end GMP.Panels.Decoder

