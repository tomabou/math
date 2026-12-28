import GMP.Time.Search.Shapes

/-!
# Two ordered intervals and the singleton test
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry GMP.Queries.Digit GMP.Cost

abbrev Bounds := Interval × Interval

def corners (s : Store) (p : Shape) : Bounds :=
  let a := node s p.1
  let b := node s p.2
  if p.2 = 0 then ((a.first,a.past),a.past,a.past)
  else ((a.first,b.first),b.past,a.past)

def readBounds (x : Store × Shape) : Run Bounds :=
  Cost.bind (treeNode x.1 x.2.1) fun a =>
  Cost.bind (treeNode x.1 x.2.2) fun b =>
  Cost.branch (Cost.eq x.2.2 0)
    (fun _ => ret ((a.first,a.past),a.past,a.past))
    (fun _ => ret ((a.first,b.first),b.past,a.past))

def measure (x : Bounds) :=
  Cost.bind (Cost.sub x.1.2 x.1.1) fun a =>
  Cost.bind (Cost.sub x.2.2 x.2.1) fun b =>
  Cost.add a b

def checkLarge (x : Store × Shape) :=
  Cost.bind (readBounds x) fun p =>
  Cost.bind (measure p) fun a =>
  Cost.lt 1 a

theorem readBounds_expr : Expr Bit readBounds := by
  unfold readBounds Node.first Node.past
  certify_cost

theorem measure_expr : Expr Bit measure := by certify_cost
theorem checkLarge_expr : Expr Bit checkLarge := by certify_cost [readBounds_expr,measure_expr]

theorem bounds_eq (s : Store) (p : Shape) : readBounds (s,p) = (corners s p,6) := by
  by_cases z : p.2 = 0 <;> simp [corners,readBounds,node,treeNode,Cost.read,Cost.bind,
    Cost.eq,Cost.branch,ret,z]

theorem measure_eq (x : Bounds) : measure x = (x.1.2 - x.1.1 + (x.2.2 - x.2.1),5) := rfl

structure Ordered (N : ℕ) (x : Bounds) : Prop where
  min : 1 ≤ x.1.1
  left : x.1.1 ≤ x.1.2
  between : x.1.2 ≤ x.2.1
  right : x.2.1 ≤ x.2.2
  max : x.2.2 ≤ N+1
  separate : x.2.1 = x.2.2 ∨ x.1.2 < x.2.1

variable {s : Store} {N K H u v w z e f : ℕ} {p a b : Shape}
  (l : GMP.Near.Physical s N K H) (g : Good s K p)
include l g

theorem ordered : Ordered N (corners s p) := by
  have top := l.range _ g.top
  rcases g.bottom with empty|⟨valid,anc⟩
  · simp only [corners,empty,ite_true]
    exact ⟨top.1,top.2.1.le,le_rfl,le_rfl,top.2.2,.inl rfl⟩
  have sub := l.range _ valid
  simp only [corners,ite_eq_right (Nat.ne_of_gt valid.1)]
  exact ⟨top.1,anc.1,sub.2.1.le,anc.2,top.2.2,.inr sub.2.1⟩

theorem inside_iff (e : ℕ) :
    region s p e ↔ inside (corners s p).1 e ∨ inside (corners s p).2 e := by
  rcases g.bottom with empty|⟨valid,anc⟩
  · simp only [region,minus,empty,owns_zero l.toLayout,not_false_eq_true,and_true,
      corners,ite_true,inside]
    simp [owns,Node.owns,not_lt]
  have top := l.range _ g.top
  have sub := l.range _ valid
  simp only [region,minus,owns,Node.owns,corners,ite_eq_right (Nat.ne_of_gt valid.1),inside]
  unfold ancestor at anc
  omega

theorem width : volume s p = (measure (corners s p)).1 := by
  have top := l.range _ g.top
  rcases g.bottom with empty|⟨valid,anc⟩
  · simp [volume,intervalLength,corners,empty,measure_eq,l.null,nullNode,Node.first,Node.past]
  have sub := l.range _ valid
  simp only [volume,intervalLength,corners,ite_eq_right (Nat.ne_of_gt valid.1),measure_eq]
  unfold ancestor at anc
  omega

theorem positive_iff : 0 < volume s p ↔ ∃ e, region s p e := by
  obtain ⟨_,la,lb,lc,_,_⟩ := ordered l g
  rw [width l g,measure_eq]
  simp only [inside_iff l g,inside]
  let x := corners s p
  constructor
  · intro h
    by_cases hl : x.1.1 < x.1.2
    · exact ⟨_,.inl ⟨le_rfl,hl⟩⟩
    exact ⟨x.2.1,.inr ⟨le_rfl,by dsimp [x] at hl ⊢; omega⟩⟩
  rintro ⟨e,h⟩
  omega

theorem large_iff : 1 < volume s p ↔ Large s p := by
  obtain ⟨_,la,lb,lc,_,_⟩ := ordered l g
  rw [width l g,measure_eq]
  simp only [Large,inside_iff l g,inside]
  let x := corners s p
  constructor
  · intro h
    by_cases hl : x.1.1 < x.1.2
    · refine ⟨x.1.1,if x.1.1+1 < x.1.2 then x.1.1+1 else x.2.1,?_⟩
      dsimp [x] at hl ⊢
      split <;> omega
    exact ⟨x.2.1,x.2.1+1,by dsimp [x] at hl ⊢; omega⟩
  rintro ⟨e,f,h⟩
  omega

theorem checkLarge_spec :
    ((checkLarge (s,p)).1 = true ↔ Large s p) ∧ (checkLarge (s,p)).2 = 14 := by
  simp [checkLarge,bounds_eq,Cost.bind,Cost.lt,← large_iff l g,width l g,measure_eq]

end GMP.Search.Parcel

