import GMP.Time.Search.WireFixed

/-!
# Reading one region and both forms of its selection code
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

attribute [local irreducible] spot constCode paint

abbrev Info := (Bool × Bool) × ℕ × ℕ

def options (z : Request × Ink × Four) : Run Info :=
  let s := z.1.1.1.1
  let m := z.1.1.1.2
  let i := z.1.2
  let q := z.2.1
  let a := z.2.2
  Cost.bind (Canopy.row (m,i)) fun u =>
  Cost.bind (Parcel.checkLarge (s,u.1)) fun b =>
  Cost.bind (Atlas.read (((m,s),a),i)) fun g =>
  Cost.bind (Cost.eq g.1 0) fun c =>
  Cost.bind (Flight.selectRank ((false,0),a,g.2)) fun e =>
  Cost.bind (exprPaintF ((s,q),e)) fun l =>
  Cost.bind (constCode l) fun d =>
  Cost.bind (spot ((s,u.1),q)) fun t =>
  ret ((c,b),t,d)
where
  exprPaintF (v : (Store × Ink) × ℕ) := paint v.1.1 v.1.2 v.2

theorem options_expr : Expr Bit options := by
  unfold options
  certify_cost [Canopy.row_expr,Parcel.checkLarge_expr,Atlas.read_expr,Flight.selectRank_expr,
    show Expr Bit options.exprPaintF from exprPaint,constCode_expr,spot_expr]

theorem unmarked (n : a.tree.node i) (q : Ink) :
    (score a.board a.tree (marks a.board q) i).1 = 0 ↔ ¬a.markedAt q i := by
  constructor
  · intro z x
    have := (score_bounds n x).1
    omega
  intro x
  have b : ∀ t < 4, item (flags a.board a.tree (marks a.board q) i) t = 0 := by
    intro t d
    have := binary a.board a.tree (marks a.board q) i t
    have y : item (flags a.board a.tree (marks a.board q) i) t ≠ 1 :=
      fun w => x ⟨t,d,tested.mp w⟩
    omega
  rw [score_eq _ _ n]
  have l := b 0 (by decide)
  have r := b 1 (by decide)
  have u := b 2 (by decide)
  have v := b 3 (by decide)
  simp [item] at l r u v
  simp [total,l,r,u,v]

def table (a : Site) (m : Canopy.Store) (i : ℕ) (q : Ink) :=
  (request a m i,q,marks a.board q)

structure Options (a : Site) (i : ℕ) (q : Ink) (b : Info) : Prop where
  clear : b.1.1 = true ↔ ¬a.markedAt q i
  large : b.1.2 = true ↔ a.large i
  ordinary : b.2.1 = a.ordinary q i
  special : b.2.2 = a.extra q i

end GMP.Search.Wire.Print

