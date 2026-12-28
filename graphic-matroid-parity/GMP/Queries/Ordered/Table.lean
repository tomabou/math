import GMP.Tour.Indexing
import GMP.Tour.Read
import GMP.Queries.Keys.Interface

/-!
# Ordered records from a generated array

Each record consists of a key and a payload, each one ordinary
index. The sort builds a permutation; the records do not move.
A lookup needs two cell reads.
-/

namespace GMP.Queries.Ordered

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell GMP.Tour Keys

abbrev Pair := ℕ × ℕ
abbrev Input := (ℕ × ℕ) × Array Pair
abbrev Table := Input × Array ℕ

def item (a : Array Pair) (i : ℕ) := a[i]?.getD (0,0)
def record (t : Table) (i : ℕ) := item t.1.2 (load t.2 i)
def count (t : Table) := t.1.1.1
def bits (t : Table) := t.1.1.2
def value (t : Table) (i : ℕ) := (record t i).1

def key (a : Array Pair) (i : ℕ) :=
  Cost.bind (Cost.read a i (0,0)) fun r => ret r.1

def get (x : Table × ℕ) :=
  Cost.bind (Cost.read x.1.2 x.2 0) fun j => Cost.read x.1.1.2 j (0,0)

def build (x : Input) := keep x (Order.indices (key x.2) x.1.1 x.1.2)

theorem get_expr : Expr Bit get := by certify_cost
theorem key_expr : ReadDigit Bit key := by unfold ReadDigit; certify_cost

theorem build_checked : Checked Bit build :=
  Order.checkedIndices (key := fun x : Input => key x.2) (n := fun x => x.1.1)
    (bits := fun x => x.1.2) (key_expr.focus (.snd .arg)) (.fst (.fst .arg)) (.snd (.fst .arg))

structure Valid (t : Table) : Prop where
  width : count t + 1 ≤ 2^(bits t)
  order : Order.Indexing (key t.1.2) (count t) t.2

structure Stores (t : Table) (g : ℕ → Pair) (n h : ℕ) : Prop extends Valid t where
  size : count t = n
  scalar : bits t = h
  src : ∀ i < n, item t.1.2 i = g i

variable {t : Table} {g : ℕ → Pair} {n h i j : ℕ}

theorem get_spec (t : Table) (i : ℕ) : get (t,i) = (record t i,3) := rfl

theorem Valid.ordered (a : Valid t) (le : i ≤ j) (hj : j < count t) :
    value t i ≤ value t j := a.order.le le hj

theorem Stores.recordAt (a : Stores t g n h) (hi : i < n) :
    ∃ j < n, record t j = g i := by
  obtain ⟨j,hj,eq⟩ := a.order.onto (show i < count t by rwa [a.size])
  exact ⟨j,a.size ▸ hj,by rw [record,eq,a.src _ hi]⟩

theorem Stores.origin (a : Stores t g n h) (hi : i < count t) :
    ∃ j < n, record t i = g j := by
  have b := a.order.bound hi
  rw [a.size] at b
  exact ⟨_,b,a.src _ b⟩

def price (n h : ℕ) := 6+7*n+h*(42+n*38)

theorem build_spec {z : Array Pair} (src : ∀ i < n, z[i]? = some (g i))
    (size : n+1 ≤ 2^h) (bound : ∀ i < n, (g i).1 < 2^h) :
    let a := build ((n,h),z)
    Stores a.1 g n h ∧ a.2 ≤ price n h := by
  have e (i) (hi : i < n) : item z i = g i := by rw [item,src _ hi]; rfl
  have fit (i) (hi : i < n) : (key z i).1 < 2^h := by
    change (item z i).1 < _
    rw [e _ hi]; exact bound _ hi
  obtain ⟨k,j⟩ := Order.indices_spec (key := key z) (c := 2) (fun _ _ => le_rfl) fit
  exact ⟨⟨⟨size,k⟩,rfl,rfl,e⟩,j⟩

end GMP.Queries.Ordered
