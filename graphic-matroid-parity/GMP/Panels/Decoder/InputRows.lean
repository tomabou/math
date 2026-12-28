import GMP.Panels.Decoder.Slot

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

open GMP.Cost GMP.Structures.Generation


abbrev Trees := Array Tree.Row × Array ℕ
abbrev Darts := (ℕ × Tour.Points) × Array ℕ

def basisAt (q : Trees × ℕ) :=
  Cost.bind (rawAt (q.1.2,q.2)) fun k =>
  Cost.bind (Cost.read q.1.1 k (false,0,0)) fun r =>
  ret (q.1,r.1)

def ranksAt (q : Darts × ℕ) :=
  Cost.bind (slotAt (q.1.2,q.2)) fun e =>
  Cost.bind (Cost.add q.1.1.1 1) fun n =>
  Cost.bind (Cost.mul 2 e) fun d =>
  Cost.bind (Cost.add n d) fun a =>
  Cost.bind (Cost.add a 1) fun b =>
  Cost.bind (Cost.read q.1.1.2 a (0,0)) fun x =>
  Cost.bind (Cost.read q.1.1.2 b (0,0)) fun y =>
  branch (Cost.le x.2 y.2)
    (fun _ => ret (q.1,x.2,y.2)) (fun _ => ret (q.1,y.2,x.2))

theorem basisAt_checked : Checked Bit (fill basisAt false) := by
  exact fill_checked (by certify_cost : Scalar Bit Bool) (by certify_cost [rawAt_expr]) _

theorem ranksAt_checked : Checked Bit (fill ranksAt (0,0)) := by
  exact fill_checked (.pair .index .index) (by certify_cost [slotAt_expr]) _

namespace Schedule

variable {E : Schedule p R} (sel : Encodes X (Fin.val ∘ E.id))

include sel

theorem basisAt_spec (basis : Tree.Chart G s rows) (j : Fin (2*p)) :
    basisAt ((rows,X),j.val) = (((rows,X),E.tree s j),14) := by
  simp only [basisAt,raw sel n j,Cost.bind,Cost.read,ret]
  change (((rows,X),(Tree.row rows (Tree.inputId (E.edge j))).1),14) = _
  by_cases on : (E.edge j).1 ∈ s
  · rw [basis.selected _ (GMP.Instance.mem_positions.mpr on)]
    simp [tree,on]
  rw [basis.other _ (mt GMP.Instance.mem_positions.mp on)]
  simp [tree,on]

theorem ranksAt_spec (n : ℕ) (j : Fin (2*p)) :
    ranksAt (((n,points),X),j.val) =
      ((((n,points),X),E.lo n (Tour.rankAt points) j,E.hi n (Tour.rankAt points) j),24) := by
  simp only [ranksAt,slot sel j,Cost.bind,Cost.add,Cost.mul,Cost.read,branch,Cost.le,ret,
    lo,hi,key,Tour.rankAt,Tour.point,Tour.arc,Bool.toNat_false,Bool.toNat_true,
    Nat.add_zero,Bool.false_eq_true,ite_false]
  split
  · next le => rw [min_eq_left (of_decide_eq_true le),max_eq_right (of_decide_eq_true le)]; rfl
  next lt =>
    have le := (lt_of_not_ge (mt decide_eq_true lt)).le
    rw [min_eq_right le,max_eq_left le]
    rfl

end Schedule

end GMP.Panels.Decoder
