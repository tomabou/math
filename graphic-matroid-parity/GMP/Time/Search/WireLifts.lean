import GMP.Time.Search.WireStamp

/-!
# Printing row links and parent lifts
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

abbrev Knob := TypeId × ℕ
abbrev Spec := Request × ℕ × Knob

def cleared (_ : ℕ) : Run Lane := ret skip
theorem cleared_expr : Expr Bit cleared := .value lane_scalar (.lit lane_scalar skip)
theorem cleared_eq (i : ℕ) : cleared i = (skip,0) := rfl

def lift (z : Spec) : Run Lane :=
  let x := z.1.1
  let i := z.1.2
  let k := z.2.2.1
  let t := z.2.2.2
  let a := x.2.2
  Cost.bind (port ((a,i),false,k,t)) fun u =>
  Cost.branch (Cost.eq z.2.1 0)
    (fun _ => Cost.bind (port ((a,i),true,k,t)) fun v =>
      emit (u,v))
    fun _ =>
      Cost.bind (Canopy.row (x.1.2,i)) fun r =>
      Cost.branch (Cost.eq r.2.1.2 0) (fun _ => cleared 0) fun _ =>
      Cost.bind (Canopy.row (x.1.2,r.2.1.2)) fun b =>
      Cost.bind (roll (((x.1.1,r.1),b.1),t)) fun d =>
      Cost.bind (port ((a,r.2.1.2),false,k,d)) fun v =>
      emit (u,v)

theorem lift_expr : Expr Bit lift := by
  unfold lift
  certify_cost [port_expr,emit_expr,cleared_expr,Canopy.row_expr,roll_expr]

def core : Sheet Request Knob :=
  ⟨colIndex.product (.fixed 32 (by decide)),lift,lift_expr⟩

def link (a : Site) (i : ℕ) (k : TypeId) (t : ℕ) :=
  arrow (.port a.site i false k t) (.port a.site i true k t)

def rise (a : Site) (i : ℕ) (k : TypeId) (t : ℕ) :=
  arrow (.port a.site i false k t)
    (.port a.site (a.tree.parent i) false k (a.kind i t))

def row (a : Site) (i j : ℕ) (k : TypeId) (t : ℕ) :=
  if j = 0 then link a i k t else
  if a.tree.parent i = 0 then skip else rise a i k t

inductive Lifts (a : Site) (i : ℕ) : Relation
  | link {k : TypeId} {z : ℕ} : a.col k → z < 32 →
      Lifts a i (.port a.site i false k z) (.port a.site i true k z)
  | rise {k : TypeId} {z : ℕ} : a.col k → z < 32 → a.tree.parent i ≠ 0 →
      Lifts a i (.port a.site i false k z)
        (.port a.site (a.tree.parent i) false k (a.kind i z))

theorem lift_eq (g : Given a N K H i m) (j : ℕ) (k : TypeId) (t : ℕ) :
    (lift (request a m i,j,k,t)).1 = row a i j k t ∧
      (lift (request a m i,j,k,t)).2 ≤ 16400 := by
  obtain ⟨_,price⟩ := roll_price g.valid.layout.toLayout g.valid.graphic
    (g.valid.tiling.bounded g.node) (a.tree.shape (a.tree.parent i)) t
  have r := g.records.row g.node.2
  have q := g.records.row (g.records.closed _ g.node.2)
  change Canopy.row (m,(a.tree.data i).2.1.2) = _ at q
  unfold Canopy.Tree.shape Canopy.Tree.parent at price
  simp only [lift,request,row,Cost.bind,Cost.branch,Cost.eq,decide_eq_true_eq,
    Canopy.Tree.parent,r,q,port_eq,emit_eq,cleared_eq]
  by_cases h : (a.tree.data i).2.1.2 = 0 <;> by_cases v : j = 0 <;>
    simp only [h,v,ite_true,ite_false] <;> exact ⟨by first | rfl | trivial,by omega⟩

end GMP.Search.Wire.Print

