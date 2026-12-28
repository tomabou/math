import GMP.Time.Search.Stop
import GMP.Structures.Auto
import GMP.Graphic.Pivot

/-!
# Dimension and index expressions

Both grid dimensions are computed from the physical sizes of the
instance. The scalar endpoint conversion implements the proof-side
decoder on all indices, including zero and the unused tail.
-/

namespace GMP.Search.Names

open GMP.Cost GMP.Graphic Ordered

def inputSizes (z : ℕ × ℕ) : Run (ℕ × Dims) :=
  Cost.bind (Cost.mul 2 z.2) fun twice =>
  Cost.bind (Cost.add twice z.1) fun first =>
  Cost.bind (Cost.mul 3 first) fun three =>
  Cost.bind (Cost.add three 2) fun width =>
  ret (first,width,twice)

theorem inputSizes_checked : Expr Bit inputSizes := by certify_cost

theorem inputSizes_eq (n m : ℕ) :
    inputSizes (n,m) = ((2*m+n,6*m+3*n+2,2*m),8) := by
  simp [inputSizes,Cost.bind,Cost.mul,Cost.add,ret]
  omega

def normalize (z : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.sub z.2 1) fun u =>
  branch (Cost.lt u z.1) (fun _ => Cost.add u 1) (fun _ =>
    Cost.bind (Cost.sub u z.1) fun v =>
    Cost.bind (Cost.div v 2) fun pair =>
    Cost.bind (Cost.add z.1 1) fun size =>
    Cost.bind (Cost.mod pair size) fun idx =>
    Cost.bind (Cost.mul 2 idx) fun off =>
    Cost.bind (Cost.mod v 2) fun side =>
    Cost.bind (Cost.add off side) fun j =>
    Cost.add size j)

theorem normalize_checked : Expr Bit normalize := by certify_cost

theorem normalize_cost (N i : ℕ) : (normalize (N,i)).2 ≤ 19 := by
  by_cases h : i-1 < N <;>
    simp [normalize,Cost.bind,Cost.sub,Cost.lt,Cost.div,Cost.add,Cost.mod,Cost.mul,branch,h]

theorem normalize_val (n m i : ℕ) : (normalize (2*m+n,i)).1 = num (decode n m i) := by
  have bit2 (j : ℕ) : (j%2 == 1).toNat = j%2 := by
    have h : j%2 = 0 ∨ j%2 = 1 := by omega
    rcases h with h|h <;> simp [h]
  by_cases h : i-1 < 2*m <;> by_cases l : i-1 < 2*m+n <;>
    simp [normalize,Cost.bind,Cost.sub,Cost.lt,Cost.div,Cost.add,Cost.mod,Cost.mul,
      branch,decode,h,l,num,Tree.inputId,Tree.rootId,aux,bit2] <;> omega

def canonical (z : ℕ × HitMark ℕ) : Run (HitMark ℕ) :=
  Cost.bind (normalize (z.1,z.2.2.2.1)) fun x =>
  Cost.bind (normalize (z.1,z.2.2.2.2)) fun y =>
  ret (z.2.1,z.2.2.1,x,y)

theorem canonical_checked : Expr Bit canonical := by certify_cost [normalize_checked]

theorem canonical_spec (n m : ℕ) (z : HitMark ℕ) :
    (canonical (2*m+n,z)).1 = endpoint (fun i => num (decode n m i)) z ∧
      (canonical (2*m+n,z)).2 ≤ 40 := by
  simp only [canonical,Cost.bind,normalize_val,ret,endpoint,true_and]
  have := normalize_cost (2*m+n) z.2.2.1
  have := normalize_cost (2*m+n) z.2.2.2
  omega

end GMP.Search.Names

