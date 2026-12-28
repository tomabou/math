import GMP.Time.Search.WireShort

/-!
# Transfers from the two half intervals
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

abbrev Half := Cuts × ℕ × ℕ

def half (z : Half) : Run Lane :=
  let x := z.1
  let r := x.1.1.1
  let i := x.1.1.2
  let y := x.1.2.2.1
  let t := x.1.2.2.2.1
  Cost.bind (read (r.1.2,z.2)) fun g =>
  Cost.bind (bisect (((r.1.1,g.2.2),x.2.2.2),t)) fun w =>
  Cost.bind (span ((r.2.2,z.2.1),z.2.2,y,w)) fun a =>
  Cost.bind (span ((r.2.2,i),x.1.2.1,y,t)) fun b =>
  emit (a,b)

def upper (x : Cuts) : Run Lane :=
  let j := x.1.2.2.2.2
  let i := x.1.1.2
  Cost.branch (Cost.lt j 2) (fun _ =>
    Cost.bind (Cost.sub x.1.2.1 1) fun d =>
    Cost.bind (Canopy.jump (x.1.1.1.1.2.2,i,d)) fun l =>
    Cost.branch (Cost.eq j 0) (fun _ => half (x,i,d))
      (fun _ => half (x,l,d))) (fun _ => cleared 0)

theorem half_expr : Expr Bit half := by
  unfold half
  certify_cost [read_expr,bisect_expr,span_expr,emit_expr]

theorem upper_expr : Expr Bit upper := by
  unfold upper
  certify_cost [half_expr,Canopy.jump_expr,cleared_expr]

def long (a : Site) (i j d : ℕ) (y : Pattern) (t : ℕ) :=
  arrow (.span a.site j d y (a.cut i j d t)) (.span a.site i (d+1) y t)

def siteUpper (a : Site) (i j d : ℕ) (y : Pattern) (t : ℕ) :=
  if j < 2 then if j = 0 then long a i i d y t else long a i (a.tree.path i d) d y t
  else skip

theorem half_eq (g : Given a N K H j m) (q : a.room j d)
    (i u : ℕ) (y : Pattern) (t : ℕ) :
    (half (label a m i (d+1) y t u,j,d)).1 = long a i j d y t ∧
      (half (label a m i (d+1) y t u,j,d)).2 ≤ 16404 := by
  have z := (bisect_price g.valid.layout.toLayout g.valid.graphic
    (g.valid.can_see g.node q) (a.band i (d+1)) t).2
  simp only [half,label,request,Cost.bind,g.read q.1,info,span_eq,emit_eq]
  exact ⟨rfl,by omega⟩

theorem upper_spec (g : Given a N K H i m) (q : a.room i (d+1))
    (j : ℕ) (y : Pattern) (t : ℕ) :
    (upper (label a m i (d+1) y t j)).1 = siteUpper a i j d y t ∧
      (upper (label a m i (d+1) y t j)).2 ≤ 16416 := by
  have h := Nat.lt_of_succ_lt q.1
  have m' := g.valid.tiling.halves g.node q.2
  have r := g.records.powers.jump g.node.2 h
  have l := half_eq g ⟨h,double_step q.2⟩ i j y t
  have b := half_eq (show Given a N K H (a.tree.path i d) m from {g with node := m'.1})
    ⟨h,m'.2⟩ i j y t
  unfold upper
  dsimp only [label,request]
  simp only [Cost.branch,Cost.lt,Cost.eq,Cost.sub,Nat.add_sub_cancel,Cost.bind,
    r,cleared_eq,siteUpper]
  simp only [decide_eq_true_eq]
  split_ifs
  all_goals first
    | exact ⟨l.1,by have u := l.2; unfold label request at u; omega⟩
    | exact ⟨b.1,by have u := b.2; unfold label request at u; omega⟩
    | exact ⟨rfl,by decide⟩

end GMP.Search.Wire.Print
