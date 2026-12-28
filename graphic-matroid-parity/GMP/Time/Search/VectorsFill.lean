import GMP.Time.Search.VectorsScan

/-!
# Filling and reading the complete array of local selectors
-/

namespace GMP.Search.Wire.Vectors

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing GMP.Structures.Generation
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ}

abbrev Array2 := Array Pair
abbrev Input := Catalog.Table × ℕ

def generate (z : Input) : Run (Catalog.Table × Pair) :=
  Cost.bind (rowIndex.coordinates (z.1.1,z.2)) fun u =>
  Cost.bind (Cost.mul z.1.1 4) fun n =>
  Cost.bind (scan (((z.1,u.1),u.2),n,0,0)) fun w => ret (w.1.1.1,w.2.2)

def prepare (z : Input) : Run (Catalog.Table × Array2) :=
  Cost.bind (Cost.add z.2 1) fun n =>
  Cost.bind (rowIndex.bound (z.1.1,n)) fun j =>
  fill generate (0,0) (j,z.1)

def use (z : Array2 × ℕ × ℕ × Pattern) :=
  Cost.bind (rowIndex.address z.2) fun i => Cost.read z.1 i (0,0)

theorem generate_checked : Checked Bit generate := by
  certify_cost [scan_checked,rowIndex.coordinates_expr]

theorem fill_checked : Checked Bit (fill generate (0,0)) :=
  GMP.Structures.Generation.fill_checked (.pair .index .index) generate_checked _

theorem prepare_checked : Checked Bit prepare := by
  certify_cost [fill_checked,rowIndex.bound_expr]

theorem use_expr : Expr Bit use := by certify_cost [rowIndex.address_expr]

def row (t : Catalog.Table) (j : ℕ) :=
  let u := (rowIndex.coordinates (t.1,j)).1
  masks (t,u.1) u.2

def size (K r : ℕ) := (K+1)*(r^4*2048)

def Accurate (t : Catalog.Table) (K : ℕ) (r : Array2) :=
  Reads r (size K t.1) (row t)

theorem generates (t : Catalog.Table) (K : ℕ) :
    Calls generate t (size K t.1) (row t) (140+t.1*848) := by
  intro i _
  let e := (rowIndex.coordinates (t.1,i)).1
  obtain ⟨d,h,c⟩ := series (t,e.1) e.2 (t.1*4)
  have p := rowIndex.coordinates_le t.1 i
  change _ ≤ 2*64+7 at p
  dsimp only [e] at h
  simp only [generate,scan,Cost.bind,Cost.mul,ret,h]
  change d ≤ 1+t.1*4*212 at c
  exact ⟨rfl,by omega⟩

theorem count (K r : ℕ) : (rowIndex.bound (r,K+1)).1 = size K r := by
  change (K+1)*(rowIndex.size r).1 = _
  rw [rowIndex_size]
  rfl

theorem prepare_spec (t : Catalog.Table) (K : ℕ) :
    let z := prepare (t,K)
    z.1.1 = t ∧ Accurate t K z.1.2 ∧ z.2 ≤ 72 + size K t.1 * (147+t.1*848) := by
  obtain ⟨e,g,c⟩ := (generates t K).spec (0,0)
  have h := rowIndex.bound_le t.1 (K+1)
  change _ ≤ 64+2 at h
  simp only [prepare,Cost.bind,Cost.add,count]
  rw [show 140+t.1*848+7 = 147+t.1*848 by omega] at c
  exact ⟨e,g,by omega⟩

theorem Accurate.read {t : Catalog.Table} {r : Array2} (h : Accurate t K r)
    (p : 0 < t.1) (l : i ≤ K) (w : rowIndex.valid t.1 y) :
    (use (r,t.1,i,y)).1 = masks (t,i) y ∧ (use (r,t.1,i,y)).2 ≤ 135 := by
  obtain ⟨u,v⟩ := rowIndex.address_spec p (Nat.lt_succ_of_le l) w
  rw [count] at u
  have c := rowIndex.address_le t.1 i y
  change _ ≤ 2*64+5 at c
  simp only [use,Cost.bind,Cost.read,h.2 _ u,row,v,Option.getD_some]
  exact ⟨trivial,by omega⟩

end GMP.Search.Wire.Vectors

