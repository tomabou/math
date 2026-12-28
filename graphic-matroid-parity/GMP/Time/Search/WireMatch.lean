import GMP.Time.Search.WireCore

/-!
# Printing the two kinds of selection gate
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

abbrev Test := (Pattern × TypeId) × ℕ × ℕ
abbrev Assignment := Request × ℕ × Test

def choose (z : Assignment) : Run Lane :=
  let r := z.1.1.2
  let m := (r.2,z.1.2)
  Cost.branch (test (r,z.2.2)) (fun _ =>
    Cost.bind (Cost.eq z.2.1 1) fun b =>
    Cost.bind (port (m,b,z.2.2.1.2,z.2.2.2.1)) fun u =>
    Cost.bind (gate (m,b,z.2.2.1.1,z.2.2.2.2)) fun v =>
    emit (u,v)) (fun _ => cleared 0)

theorem choose_expr : Expr Bit choose := by
  certify_cost [test_expr,port_expr,gate_expr,emit_expr,cleared_expr]

def pairs : Sheet Request Test :=
  ⟨firstIndex.product (.product (.fixed 32 (by decide)) (.fixed 34 (by decide))),choose,choose_expr⟩

inductive Matches (a : Site) (i : ℕ) : Relation where
  | select {w : Bool} {y : Pattern} {k : TypeId} {z t : ℕ} :
      a.row y → a.col k → z < 32 → t < 34 → a.hit y k z t →
      Matches a i (.port a.site i w k z) (.gate a.site i w y t)

def tapped (a : Site) (i : ℕ) (w : Bool) (y : Pattern) (k : TypeId) (z t : ℕ) :=
  arrow (.port a.site i w k z) (.gate a.site i w y t)

theorem on (a : Site) (m : Canopy.Store) (i j : ℕ) (y : Pattern) (k : TypeId)
    (z t : ℕ) (h : a.hit y k z t) :
    (choose (request a m i,j,(y,k),z,t)).1 = tapped a i (decide (j=1)) y k z t := by
  have := (test_spec a.film y k z t).1.mpr h
  simp only [choose,request,Cost.branch,this,ite_true,Cost.bind,Cost.eq,port_eq,gate_eq,emit_eq]
  rfl

theorem off (a : Site) (m : Canopy.Store) (i j : ℕ) (y : Pattern) (k : TypeId)
    (z t : ℕ) (h : ¬ a.hit y k z t) :
    (choose (request a m i,j,(y,k),z,t)).1 = skip := by
  have x : (test (a.film,(y,k),z,t)).1 ≠ true :=
    fun g => h ((test_spec a.film y k z t).1.mp g)
  simp only [choose,request,Cost.branch,x,Bool.false_eq_true,ite_false,cleared_eq]

theorem choose_price (a : Site) (m : Canopy.Store) (i j : ℕ) (y : Pattern) (k : TypeId)
    (z t : ℕ) : (choose (request a m i,j,(y,k),z,t)).2 ≤ 281 := by
  have d := (test_spec a.film y k z t).2
  by_cases q : (test (a.film,(y,k),z,t)).1 = true <;>
    simp only [choose,request,Cost.branch,q,ite_true,Bool.false_eq_true,ite_false,Cost.bind,Cost.eq,
      port_eq,gate_eq,emit_eq,cleared_eq] <;> omega

end GMP.Search.Wire.Print

