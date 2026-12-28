import GMP.Queries.Anchor.Address
import GMP.Queries.Ordered.Compile

/-!
# The directory of token occurrences

Rows carry a channel, a global payload and two fixed tuples of
numerical coordinates. Each occurrence in the sorted directory
points back to its input slot. Repeated tokens and repeated slots
are intentional.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys Keys.Index
open Ordered (Table Stores)

abbrev Item (A : Type) := ℕ × A
abbrev Entry (A : Type) (d : ℕ) := Row (Item A × Tuple (d+1))
abbrev Entries (A : Type) (d : ℕ) := Array (Entry A d)

variable {A : Type} {d h L n M C : ℕ}

def get (z : A) (d : ℕ) (s : Entries A d × ℕ) :=
  Cost.read s.1 s.2 (0,(0,z),zero (d+1))

def rows (z : A) (d : ℕ) (s : Entries A d) (n : ℕ) := collect (get z d) s n

def strip (r : Entry A d) : Row (Item A) := (r.1,r.2.1)
def key (L : ℕ) (r : Entry A d) (i : ℕ) := r.2.1.1*L + i

def atToken (z : A) (d : ℕ) : Read (ℕ × Entries A d) Ordered.Pair :=
  fun s =>
  Cost.bind (Cost.div s.2 (2^(d+1))) fun j =>
  Cost.bind (Cost.mod s.2 (2^(d+1))) fun i =>
  Cost.bind (get z d (s.1.2,j)) fun r =>
  Cost.bind (select (d+1) (r.2.2,i)) fun a =>
  Cost.bind (Cost.mul r.2.1.1 s.1.1) fun q =>
  Cost.bind (Cost.add q a) fun b =>
  ret (b,r.1)

theorem get_expr (a : Scalar Bit A) (z : A) (d : ℕ) : Expr Bit (get z d) := by
  have sc : Scalar Bit (Entry A d) := .pair .index (.pair (.pair .index a) (tuple (d+1)))
  exact .read sc (.fst .arg) (.snd .arg) (.lit sc _)

theorem atToken_expr (a : Scalar Bit A) (z : A) (d : ℕ) : Expr Bit (atToken z d) := by
  certify_cost [get_expr a z d,select_expr (d+1)]

variable {s : Entries A d} {z : A}

def stream (z : A) (d L : ℕ) (s : Entries A d) (i : ℕ) :=
  let r := (get z d (s,i / 2^(d+1))).1
  (key L r (select (d+1) (r.2.2,i % 2^(d+1))).1,r.1)

def Bounds (M C L : ℕ) (x : Multiset (Entry A d)) :=
  Legal M x ∧ ∀ r ∈ x, r.2.1.1 < C ∧ Within (d+1) r.2.2 L

theorem atToken_spec (z : A) (d L : ℕ) (s : Entries A d) (i : ℕ) :
    (atToken z d ((L,s),i)).1 = stream z d L s i ∧
    (atToken z d ((L,s),i)).2 ≤ 11+4*(d+1) := by
  refine ⟨rfl,?_⟩
  simp only [atToken,Cost.bind,Cost.add,Cost.mul,Cost.div,Cost.mod,ret]
  have tm := select_cost (d+1) (get z d (s,i/2^(d+1))).1.2.2 (i%2^(d+1))
  have e : (get z d (s,i/2^(d+1))).2 = 1 := rfl
  omega

def Belongs (x : Multiset (Entry A d)) (L : ℕ) (p : Ordered.Pair) :=
  ∃ r ∈ x, ∃ a ∈ tokens (d+1) r.2.2, p = (key L r a,r.1)

theorem occurs {i : ℕ} (l : i < n*2^(d+1)) :
    Belongs (rows z d s n) L (stream z d L s i) := by
  have m := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(d+1))).mpr l
  refine ⟨_,collect_mem.mpr ⟨_,m,rfl⟩,_,token_iff.mpr
    ⟨_,Nat.mod_lt i (by positivity : 0 < 2^(d+1)),rfl⟩,rfl⟩

theorem represented {r : Entry A d} {a : ℕ} (m : r ∈ rows z d s n)
    (u : a ∈ tokens (d+1) r.2.2) (L : ℕ) :
    ∃ i < n*2^(d+1), stream z d L s i = (key L r a,r.1) := by
  obtain ⟨j,hj,rfl⟩ := collect_mem.mp m
  obtain ⟨i,hi,rfl⟩ := token_iff.mp u
  refine ⟨j*2^(d+1)+i,(addr_limit hi j).trans_le (Nat.mul_le_mul_right _ hj),?_⟩
  rw [stream,addr_read hi]
  rw [Nat.add_comm (j*2^(d+1)) i,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

structure Listed (t : Table) (x : Multiset (Entry A d)) (L : ℕ) : Prop where
  valid : Ordered.Valid t
  size : Ordered.count t = x.card * 2^(d+1)
  covers : ∀ r ∈ x, ∀ a ∈ tokens (d+1) r.2.2, ∃ j < Ordered.count t,
    Ordered.record t j = (key L r a,r.1)
  record : ∀ i < Ordered.count t, Belongs x L (Ordered.record t i)

theorem listed {t : Table} (a : Stores t (stream z d L s) (n*2^(d+1)) h) :
    Listed t (rows z d s n) L := by
  refine ⟨a.toValid,by simp [a.size,rows,collect],?_,?_⟩
  · intro r hr i hi
    obtain ⟨j,hj,e⟩ := represented hr hi L
    obtain ⟨u,v,w⟩ := a.recordAt hj
    exact ⟨u,by rw [a.size]; exact v,w.trans e⟩
  · intro i hi
    obtain ⟨j,hj,e⟩ := a.origin hi
    rw [e]
    exact occurs hj

end GMP.Queries.Anchor
