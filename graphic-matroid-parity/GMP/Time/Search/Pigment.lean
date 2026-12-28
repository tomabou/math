import GMP.Time.Search.UnitSide

/-!
# One directed incidence predicate for each orientation

The path-side description uses exactly two endpoint pairs. The point
side evaluates their symmetric difference at exactly two leaf ranks.
An agreement at the two points is a cancellation, including at a
repeated rank. Each of the two directions will be used separately.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

abbrev Ink := Ends × Ends

def points (t : Term) : Points := (t.1.1,t.2.1)
def brush (t : Term) : Ink := (t.1.2,t.2.2)

def wash (c : Store) (p : Ink) (e : ℕ) :=
  crossing c e p.1.1 p.1.2 + crossing c e p.2.1 p.2.2

def paint (c : Store) (p : Ink) (e : ℕ) :=
  Cost.bind (path c e p.1.1 p.1.2) fun a =>
  Cost.bind (path c e p.2.1 p.2.2) fun b =>
  Cluster.xor a b

def contact (c : Store) (p : Points) (q : Ink) :=
  wash c q p.1 + wash c q p.2

def validPoints (N : ℕ) (p : Points) := Valid N p.1 ∧ Valid N p.2

def validInk (N : ℕ) (p : Ink) :=
  Valid (N+1) p.1.1 ∧ Valid (N+1) p.1.2 ∧ Valid (N+1) p.2.1 ∧ Valid (N+1) p.2.2

def Side (c : Store) (n : ℕ) (b : Bool) (t : Term) :=
  UnitSide c n b t.1 ∧ UnitSide c n b t.2

theorem exprPaint : Reads Bit (fun z : Store × Ink => paint z.1 z.2) := by
  change Expr Bit (fun z : (Store × Ink) × ℕ => paint z.1.1 z.1.2 z.2)
  unfold paint
  certify_cost [exprPath (F := Bit)]

theorem paint_spec (c : Store) (N : ℕ) (p : Ink) :
    ReadsMask N 36 (wash c p) (paint c p) := by
  intro e _
  obtain ⟨_,first⟩ := path_spec c e p.1.1 p.1.2
  obtain ⟨_,last⟩ := path_spec c e p.2.1 p.2.2
  have cost := (xor_spec (path c e p.1.1 p.1.2).1 (path c e p.2.1 p.2.2).1).2
  simp only [paint,Cost.bind]
  exact ⟨xor_value _ _,by omega⟩

variable {c : Store} {a : Probe.Rows} {n N H : ℕ} {p : Ink} {q : Points}
    {t u : Term} {b d : Bool}

theorem wash_null (g : Incidence c N) (p : Ink) : wash c p 0 = 0 := by
  simp [wash,crossing_zero g]

theorem Side.coordinates (h : Side c n b t) : validPoints (2*n+1) (Geometry.points t) :=
  ⟨h.1.point,h.2.point⟩

theorem Side.paths (h : Side c n b t) (l : Prepared n a c H) :
    validInk (2*n+1) (Geometry.brush t) :=
  ⟨(h.1.way.bounds l).1,(h.1.way.bounds l).2,h.2.way.bounds l⟩

theorem Side.cancel_left (l : Prepared n a c H) (left : Side c n false t) (right : Side c n d u) :
    contact c (points t) (brush u) = 0 := by
  rw [contact,points,left.1.other rfl,left.2.other rfl]
  simp only [wash,brush,right.1.way.unused l,right.2.way.unused l,add_zero]

theorem Side.cancel_right (c : Store) (right : Side c n true u) (p : Points) :
    contact c p (brush u) = 0 := by
  simp only [contact,wash,brush,right.1.selected rfl,right.2.selected rfl,crossing_same,add_zero]

theorem directed (l : Prepared n a c H) (left : Side c n b t) (right : Side c n d u) :
    contact c (points t) (brush u) + contact c (points u) (brush t) ≠ 0 ↔
    (b = true ∧ d = false ∧ contact c (points t) (brush u) ≠ 0) ∨
    (d = true ∧ b = false ∧ contact c (points u) (brush t) ≠ 0) := by
  cases b <;> cases d
  · simp [left.cancel_left l right,right.cancel_left l left]
  · simp [left.cancel_left l right]
  · simp [right.cancel_left l left]
  simp [left.cancel_right c,right.cancel_right c]

end GMP.Search.Geometry
