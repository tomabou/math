import GMP.Panels.Fresh
import GMP.Panels.Bounded
import GMP.Shell.Meta

/-!
# Preparing a nontrivial initial partition in one pass

Only even shell names with a common incoming column share a
color. A central odd address keeps its own name. Unused addresses
are included in the historical lists but begin nonpending.
-/

namespace GMP.Panels.Seed

open GMP.Cost GMP.Shell Colors

def tied (m : Meta) (x : ℕ) :=
  decide (3 ≤ m.kind) && m.entranceHigh && decide (x%2 = 0)

def Fields (m : Meta) (x : ℕ) : Bool × ℕ :=
  (decide (m.kind ≠ 0),if tied m x then m.zeroId else x)

def row (z : Array Meta × ℕ) : Run (Bool × ℕ) :=
  Cost.bind (Cost.read z.1 z.2 Meta.blank) fun m =>
  Cost.bind (Cost.eq m.kind 0) fun blank =>
  Cost.bind (Cost.neg blank) fun active =>
  Cost.bind (Cost.le 3 m.kind) fun shell =>
  Cost.bind (Cost.mod z.2 2) fun side =>
  Cost.bind (Cost.eq side 0) fun even =>
  Cost.bind (Cost.conj shell m.entranceHigh) fun high =>
  Cost.bind (Cost.conj high even) fun low =>
  branch (ret low)
    (fun _ => ret (active,m.zeroId))
    (fun _ => ret (active,z.2))

theorem row_expr : Expr Bit row := by certify_cost

theorem row_eq (a : Array Meta) (i : ℕ) :
    row (a,i) = (Fields (Meta.readAt a i) i,17) := by
  have choose (active low : Bool) (x y : ℕ) :
      branch (ret low) (fun _ => ret (active,y)) (fun _ => ret (active,x)) =
        ((active,if low then y else x),1) := by cases low <;> rfl
  unfold row Fields Meta.readAt tied
  simp only [Cost.bind,Cost.read,Cost.eq,Cost.neg,Cost.le,Cost.mod,
    Cost.conj,choose,ne_eq,decide_not]
  rfl

abbrev Build := Array Meta × Store

def put (z : ℕ × Build) : Run Build :=
  Cost.bind (row (z.2.1,z.1)) fun p =>
  Cost.bind (Cost.read z.2.2.2 p.2 (0,0)) fun h =>
  Cost.bind (Cost.add h.2 1) fun count =>
  Cost.bind (edit ((z.2.1,z.2.2.2,p.2,z.1,count),z.2.2.1) z.1 (p.1,p.2,h.1)) fun t =>
  let u := edit ((t.1.1,t.2),t.1.2.1) t.1.2.2.1 t.1.2.2.2
  ((u.1.1.1,u.1.1.2,u.1.2),u.2)

theorem put_checked : Checked Bit put := by certify_cost [row_expr]

def init (a : Array Meta) : Run Build :=
  Cost.bind (Cost.size a) fun n =>
  Cost.bind (extend (a,n) n (false,0,0)) fun t =>
  Cost.bind (extend t t.1.2 (0,0)) fun z =>
  Commit.bounded put (z.1.1.2,z.1.1.1,z.1.2,z.2)

theorem init_checked : Checked Bit init := by
  certify_cost [Commit.bounded_checked put_checked]

variable {n : ℕ} {a : Array Meta} {u : Front (Fin n)}

structure Fits (a : Array Meta) (u : Front (Fin n)) : Prop where
  size : a.size = n
  row : ∀ i : Fin n, Fields (Meta.readAt a i.val) i.val = (u.keep i,(u.tint i).val)

def added (s : Store) (u : Front (Fin n)) (i : Fin n) : Store :=
  let c := u.tint i
  let old := s.2[c.val]?.getD (0,0)
  (s.1.setIfInBounds i.val (u.keep i,c.val,old.1),
    s.2.setIfInBounds c.val (i.val,old.2+1))

theorem put_eq (ok : Fits a u) (s : Store) (i : Fin n) :
    put (i.val,a,s) = ((a,added s u i),25) := by
  simp only [put,row_eq,ok.row,Cost.bind,Cost.read,Cost.add,edit,Cost.write,added]

end GMP.Panels.Seed
