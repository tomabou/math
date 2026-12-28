import GMP.Time.Search.EmitCell
import GMP.Time.Lookup

/-!
# The full incidence table and a constant-cost lookup

All addresses below the allocated size are generated in increasing
order, including invalid combinations. The bound is independent of
the marks. No table is supplied as part of the input.
-/

namespace GMP.Search.Geometry.Catalog

open GMP.Cost GMP.Queries.Digit GMP.Cluster GMP.Structures.Generation

abbrev Table := ℕ × Array Cell

def materialize := fill generate (false,false)

def prepare (x : Store × ℕ × ℕ × ℕ) : Run (Store × Table) :=
  Cost.bind (Cost.Chunk.scale x.2.2.2) fun z =>
  Cost.bind (Cost.add z.2 1) fun t =>
  Cost.bind (Cost.mul 2 t) fun b =>
  Cost.bind (Cost.add x.2.2.1 1) fun r =>
  Cost.bind (firstIndex.bound (b,r)) fun n =>
  Cost.bind (materialize (n,x.1,x.2.1,z.1,b)) fun u =>
  ret (u.1.1,u.1.2.2.2,u.2)

def query (x : Table × Input) : Run Cell :=
  Cost.bind (firstIndex.address (x.1.1,x.2)) fun a =>
  Cost.read x.1.2 a (false,false)

theorem materialize_checked : Checked Bit materialize :=
  fill_checked (.pair .bit .bit) generate_checked _

theorem prepare_checked : Checked Bit prepare := by
  unfold prepare
  certify_cost [Cost.Chunk.scale_checked (F := Bit),firstIndex.bound_expr,materialize_checked]

theorem query_expr : Expr Bit query := by
  unfold query
  certify_cost [firstIndex.address_expr]

def count (K d : ℕ) := (K+1)*(base d ^ 5 * 8192)

def price (K d : ℕ) := 103 + 4*d + count K d * (3260+140*d)

def Accurate (s : Store) (N K d : ℕ) (a : Table) :=
  a.1 = base d ∧ Reads a.2 (count K d) (cell s N d)

theorem count_eq (K d : ℕ) :
    (firstIndex.bound (base d,K+1)).1 = count K d := by
  change (K+1)*(firstIndex.size (base d)).1 = _
  rw [firstIndex_size]
  rfl

theorem query_price (x : Table × Input) : (query x).2 ≤ 183 := by
  have := firstIndex.address_le x.1.1 x.2.1 x.2.2
  rw [firstIndex_work] at this
  change (firstIndex.address (x.1.1,x.2)).2 ≤ 2*88+5 at this
  simp only [query,Cost.bind,Cost.read]
  omega

variable {s : Store} {N K H d i : ℕ} {a : Table} {y : Pattern} {k : TypeId}

theorem prepare_spec (L : Layout s N K H) (g : Incidence s N) (d : ℕ) :
    let z := prepare (s,N,K,d)
    z.1.1 = s ∧ Accurate s N K d z.1.2 ∧ z.2 ≤ price K d := by
  obtain ⟨env,readings,total⟩ := (generate_spec L g d).spec (false,false)
  have bound := firstIndex.bound_le (base d) (K+1)
  rw [firstIndex_work] at bound
  rw [count_eq] at env readings total
  simp only [prepare,Cost.bind,Cost.Chunk.scale_eq,Cost.add,Cost.mul,ret,
    ← show base d = 2*(2^d+1) from rfl,materialize,count_eq,env]
  refine ⟨trivial,⟨rfl,readings⟩,?_⟩
  unfold price
  rw [show 3253 + 140*d + 7 = 3260 + 140*d by omega] at total
  omega

theorem Accurate.get (ok : Accurate s N K d a) (hi : i ≤ K) (hy : fits d y) (hk : proper d k) :
    (query (a,i,y,k)).1 = matrix s N d i y k := by
  have h : firstIndex.valid (base d) (y,k) := ⟨hy.valid,hk.valid⟩
  obtain ⟨lt,eq⟩ := firstIndex.address_spec (base_pos d) (Nat.lt_succ_of_le hi) h
  rw [count_eq] at lt
  simp only [query,Cost.bind,Cost.read,ok.1,ok.2.2 _ lt,cell,eq,output,Option.getD_some]

theorem Accurate.evaluates {p : Ink} {e : ℕ} (ok : Accurate s N K d a)
    (L : Layout s N K H) (g : Incidence s N)
    (hi : i ≤ K) (hp : validInk N p) (he : e ≤ N) (mem : owns s i e) (f : ℕ) :
    accepts (query (a,i,pattern s d i p,kind s d i e)).1 (wash s p f) ↔
      handles s N d i e p ∧ contact s (e,f) p ≠ 0 := by
  rw [ok.get hi (pattern_fits _ _ _ _) (kind_proper _ _ _ _)]
  exact matrix_spec L g hi hp he mem d f

end GMP.Search.Geometry.Catalog

