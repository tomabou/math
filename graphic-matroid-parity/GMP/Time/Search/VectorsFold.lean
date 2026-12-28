import GMP.Time.Search.VectorsSet

/-!
# Arithmetic construction of a row of Boolean incidence selectors
-/

namespace GMP.Search.Wire.Vectors

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing GMP.Structures.Generation
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ}

abbrev Pair := ℕ × ℕ

def prepend (z : Bool × ℕ) : Run ℕ :=
  Cost.bind (Cost.mul 2 z.2) fun x =>
  Cost.branch (ret z.1) (fun _ => Cost.add x 1) (fun _ => ret x)

theorem prepend_expr : Expr Bit prepend := by certify_cost

theorem prepend_spec (v : Bool) (i : ℕ) :
    (prepend (v,i)).1 = Nat.bit v i ∧ (prepend (v,i)).2 ≤ 4 := by
  cases v <;> simp [prepend,Cost.bind,Cost.mul,Cost.branch,Cost.add,ret]

def build (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.bit (f (n-(j+1))) (build f n j)

theorem build_lt (f : ℕ → Bool) (n j : ℕ) : build f n j < 2^j := by
  induction j with
  | zero => simp [build]
  | succ j ih =>
    rw [build,pow_succ]
    cases f (n-(j+1)) <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega

theorem build_spec (f : ℕ → Bool) (l : i < j) (h : j ≤ n) :
    (build f n j).testBit i = f (n-j+i) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [build]
    cases i with
    | zero => simp only [Nat.testBit_bit_zero,Nat.add_zero]
    | succ i =>
      rw [Nat.testBit_bit_succ,ih (by omega) (by omega),show n-j+i = n-(j+1)+(i+1) by omega]

def read (v : Film) (y : Pattern) (j : ℕ) :=
  (Catalog.query (v.1,v.2,y,(colIndex.unrank (v.1.1,j)).1)).1

def combine (v : Film) (y : Pattern) (i : ℕ) : Pair :=
  (build (fun j => (read v y j).1) (v.1.1*4) i,
   build (fun j => !(read v y j).2) (v.1.1*4) i)

def masks (v : Film) (y : Pattern) := combine v y (v.1.1*4)

theorem masks_spec (v : Film) (h : 0 < v.1.1) (x : colIndex.valid v.1.1 k) (y : Pattern) :
    let i := number v.1.1 k
    let r := (Catalog.query (v.1,v.2,y,k)).1
    (masks v y).1.testBit i = r.1 ∧ (masks v y).2.testBit i = !r.2 := by
  have t : number v.1.1 k < v.1.1*4 := colIndex.range _ _ h x
  simp only [masks,combine]
  rw [build_spec _ t le_rfl,build_spec _ t le_rfl]
  simp only [Nat.sub_self,Nat.zero_add,read,number,
    colIndex.inverse _ _ h x]
  exact ⟨trivial,trivial⟩

end GMP.Search.Wire.Vectors

