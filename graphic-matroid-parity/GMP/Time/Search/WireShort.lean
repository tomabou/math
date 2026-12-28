import GMP.Time.Search.WireBand

/-!
# A side gate at height zero
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

def side (x : Cuts) : Run Lane :=
  let r := x.1.1.1
  let i := x.1.1.2
  let y := x.1.2.2.1
  let t := x.1.2.2.2.1
  Cost.bind (Cost.add x.2.2.1 x.1.2.2.2.2) fun j =>
  Cost.branch (Cost.eq i j) (fun _ => cleared 0) fun _ =>
  Cost.bind (Canopy.row (r.1.2,j)) fun h =>
  Cost.bind (slice (((r.1.1,h.1),x.2.2.2),t)) fun v =>
  Cost.bind (gate ((r.2.2,j),true,y,v)) fun a =>
  Cost.bind (span ((r.2.2,i),0,y,t)) fun b =>
  emit (a,b)

theorem side_expr : Expr Bit side := by
  unfold side
  certify_cost [cleared_expr,Canopy.row_expr,slice_expr,gate_expr,span_expr,emit_expr]

def short (a : Site) (i j : ℕ) (y : Pattern) (t : ℕ) :=
  arrow (.gate a.site j true y (a.pick i j t)) (.span a.site i 0 y t)

def siteSide (a : Site) (i j : ℕ) (y : Pattern) (t : ℕ) :=
  if i = sibling a i j then skip else short a i (sibling a i j) y t

theorem side_spec (g : Given a N K H i m) (z : a.room i 0)
    (u : j < 5) (y : Pattern) (t : ℕ) :
    (side (label a m i 0 y t j)).1 = siteSide a i j y t ∧
      (side (label a m i 0 y t j)).2 ≤ 16403 := by
  have s := (g.sibling z u).1
  have price := (slice_price g.valid.layout.toLayout g.valid.graphic
    (g.valid.tiling.bounded s) (a.band i 0) t).2
  have r := g.records.row s.2
  unfold Canopy.Tree.shape at price
  simp only [side,label,info,request,Cost.bind,Cost.add,Cost.branch,Cost.eq,decide_eq_true_eq,
    Canopy.Tree.path_zero,← show sibling a i j = a.tree.base (a.tree.parent i)+j from rfl,
    r,gate_eq,span_eq,emit_eq,cleared_eq,siteSide]
  by_cases q : i = sibling a i j
  · simp only [ite_eq_left q]
    exact ⟨trivial,by omega⟩
  simp only [ite_eq_right q]
  exact ⟨rfl,by omega⟩

end GMP.Search.Wire.Print
