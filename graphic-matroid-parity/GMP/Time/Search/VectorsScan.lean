import GMP.Time.Search.VectorsFold

/-!
# Scanning the source columns from the last to the first
-/

namespace GMP.Search.Wire.Vectors

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing GMP.Structures.Generation
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ}

abbrev Work := (Film × Pattern) × ℕ × Pair

def step (z : ℕ × Work) : Run Pair :=
  let t := z.2.1.1
  Cost.bind (Cost.add z.1 1) fun p =>
  Cost.bind (Cost.sub z.2.2.1 p) fun j =>
  Cost.bind (colIndex.unrank (t.1.1,j)) fun k =>
  Cost.bind (Catalog.query (t.1,t.2,z.2.1.2,k)) fun r =>
  Cost.bind (Cost.neg r.2) fun b =>
  Cost.bind (prepend (r.1,z.2.2.2.1)) fun x =>
  Cost.bind (prepend (b,z.2.2.2.2)) fun y => ret (x,y)

def collect (z : ℕ × Work) : Run Work :=
  Cost.bind (step z) fun x => ret (z.2.1,z.2.2.1,x)

def scan (z : Work) := Cost.loop z.2.1 (fun i w => collect (i,w)) z

theorem step_expr : Expr Bit step := by
  certify_cost [colIndex.unranked,Catalog.query_expr,prepend_expr]

theorem collect_checked : Checked Bit collect := by certify_cost [step_expr]
theorem scan_checked : Checked Bit scan := by certify_cost [collect_checked]

theorem step_spec (v : Film) (y : Pattern) (i : ℕ) :
    let j := v.1.1*4
    let x := step (i,(v,y),j,combine v y i)
    x.1 = combine v y (i+1) ∧ x.2 ≤ 209 := by
  let z := v.1.1*4-(i+1)
  have c := colIndex.unrank_le (v.1.1,z)
  change _ ≤ 8 at c
  have d := Catalog.query_price (v.1,v.2,y,(colIndex.unrank (v.1.1,z)).1)
  have m := prepend_spec (read v y z).1 (combine v y i).1
  have n := prepend_spec (!(read v y z).2) (combine v y i).2
  simp only [step,Cost.bind,Cost.add,Cost.sub,Cost.neg,ret]
  change _ ∧ 1+(1+((colIndex.unrank (v.1.1,z)).2+
    ((Catalog.query (v.1,v.2,y,(colIndex.unrank (v.1.1,z)).1)).2+
    (1+((prepend ((read v y z).1,(combine v y i).1)).2+
    ((prepend (!(read v y z).2,(combine v y i).2)).2+0+1)+1)+1)+1)+1)+1)+1 ≤ _
  exact ⟨Prod.ext m.1 n.1,by omega⟩

theorem series (v : Film) (y : Pattern) (n : ℕ) :
    let j := v.1.1*4
    ∃ d, Cost.loop n (fun i w => collect (i,w)) ((v,y),j,0,0) =
      (((v,y),j,combine v y n),d) ∧ d ≤ 1+n*212 := by
  induction n with
  | zero => exact ⟨_,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨d,e,c⟩ := ih
    obtain ⟨t,p⟩ := step_spec v y n
    refine ⟨d+((step (n,(v,y),v.1.1*4,combine v y n)).2+0+1)+2,?_,by omega⟩
    rw [Cost.loop_succ,e]
    simp only [collect,Cost.bind,t,ret]

end GMP.Search.Wire.Vectors

