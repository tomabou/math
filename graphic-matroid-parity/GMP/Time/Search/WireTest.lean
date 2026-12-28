import GMP.Time.Search.WireBase

/-!
# Checking selector incidences, including marked singletons
-/

namespace GMP.Search.Wire

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Atlas.Tree} {K N H i j e : ℕ}

attribute [local irreducible] dot Geometry.Catalog.query

abbrev Film := Catalog.Table × ℕ
abbrev Check := Film × (Pattern × TypeId) × ℕ × ℕ

def combine (x : ℕ × ℕ) := dot 5 x.1 x.2

theorem combine_expr : Expr Bit combine := exprDot 5

def readBit (x : ℕ × ℕ) :=
  Cost.branch (Cost.lt x.2 32)
    (fun _ => combine x) (fun _ => Cost.eq x.2 33)

def constCode (b : Bool) := Cost.branch (ret b) (fun _ => ret 33) (fun _ => ret 32)

def test (q : Check) : Run Bool :=
  Cost.bind (Catalog.query (q.1.1,q.1.2,q.2.1)) fun c =>
  Cost.bind (readBit q.2.2) fun b =>
  Cost.bind (Cluster.xor c.2 b) fun z => Cost.conj c.1 z

def acceptsAt (q : Film) (y : Pattern) (k : TypeId) (b : Bit) :=
  accepts (Catalog.query (q.1,q.2,y,k)).1 b

theorem readBit_expr : Expr Bit readBit := by
  certify_cost [combine_expr]

theorem constCode_expr : Expr Bit constCode := by certify_cost

theorem test_expr : Expr Bit test := by
  unfold test Cluster.xor
  certify_cost [Catalog.query_expr,readBit_expr]

theorem direct (z : ℕ) {t : ℕ} (a : t < 32) :
    value (readBit (z,t)) = value (dot 5 z t) := by
  simp only [readBit,combine,Cost.branch,Cost.lt,a,decide_true,ite_true,value]

theorem constCode_price (b : Bool) :
    (constCode b).1 < 34 ∧ (constCode b).2 = 1 := by cases b <;> decide

theorem constant (z : ℕ) (b : Bool) :
    value (readBit (z,(constCode b).1)) = flag (b = true) := by cases b <;> rfl

theorem readBit_price (z t : ℕ) : (readBit (z,t)).2 ≤ 87 := by
  have := dot_le 5 z t
  unfold readBit Cost.branch
  by_cases h : t < 32 <;> simp only [Cost.lt,Cost.eq,combine,h,decide_true,decide_false,
    Bool.false_eq_true,ite_true,ite_false] <;> omega


theorem test_spec (q : Film) (y : Pattern) (k : TypeId) (z t : ℕ) :
    ((test (q,(y,k),z,t)).1 = true ↔ acceptsAt q y k (value (readBit (z,t)))) ∧
      (test (q,(y,k),z,t)).2 ≤ 276 := by
  have a := Catalog.query_price (q.1,q.2,y,k)
  have b := readBit_price z t
  have d := (xor_spec (Catalog.query (q.1,q.2,y,k)).1.2 (readBit (z,t)).1).2
  simp only [test,Cost.bind,Cost.conj,Bool.and_eq_true,acceptsAt,accepts,value,
    ← xor_value]
  refine ⟨and_congr_right (fun _ => ?_),by omega⟩
  generalize Cluster.xor _ _ = g
  unfold flag
  by_cases h : g.1 = true <;> simp [h]

end GMP.Search.Wire

