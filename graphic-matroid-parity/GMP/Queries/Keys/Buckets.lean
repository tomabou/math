import GMP.Queries.Keys.Trie
import GMP.Structures.Trie.Extend
import GMP.Structures.Mutations

/-!
# Dynamic incidence lists for tagged keys

The triple consists of an address, a tag and a fixed tuple of
coordinates. Only the first two are array indices. The tuple is
indexed by following its digits in the trie.
-/

namespace GMP.Queries.Keys.Buckets

open GMP.Cost GMP.Structures

abbrev Item (k : Format) := ℕ × ℕ × k.Data
abbrev Data := Trie.Storage × Rings.Data

def name {k : Format} (t : Trie.Storage) (h : ℕ) (x : Item k) :=
  Format.number t h x.2.1 x.2.2

def start (s : ℕ × ℕ) : Run Data :=
  Cost.bind (Cost.add s.1 s.2) fun n =>
  Cost.bind (Cost.add n 1) fun b =>
  Cost.bind (Trie.allocRoots (s.2,s.2)) fun t =>
  frame Rings.start (t,b)

def more (_ : ℕ) (x : ℕ × Data) : Run (ℕ × Data) :=
  Cost.bind (frame Trie.longer ((x.1,x.2.2),x.2.1)) fun a =>
  let b := frame Rings.longer ((a.1.1,a.2),a.1.2)
  ((b.1.1.1,b.1.1.2,b.1.2),b.2)

def reserve (x : ℕ × Data) : Run Data :=
  let p := loop x.1 more x
  (p.1.2,p.2)

theorem start_checked : Checked Bit start := by
  certify_cost [Trie.alloc_checked (F := Bit),Rings.start_checked (F := Bit)]

theorem reserve_checked : Checked Bit reserve := by
  certify_cost [Trie.longer_checked (F := Bit),Rings.longer_checked (F := Bit)]

structure Spec (M N h cap : ℕ) {k : Format} (s : Data) (l : List (Item k)) : Prop where
  roots : N ≤ s.1.1
  valid : Trie.Valid s.1 cap
  active : ∀ x ∈ l, 0 < name s.1 h x
  ring : Rings.Stored M (cap+1) Prod.fst (name s.1 h) l s.2

variable {M N h cap : ℕ} {k : Format} {s : Data} {l : List (Item k)}

theorem start_spec (M N h : ℕ) (k : Format) :
    Spec (k := k) M N h N (start (M,N)).1 [] ∧
    (start (M,N)).2 ≤ 32 + 11*M + 17*N := by
  refine ⟨⟨le_rfl,Trie.alloc_valid le_rfl,by simp,?_⟩,?_⟩
  · change Rings.Stored _ _ _ _ _ (Rings.start (M+N+1)).1
    rw [Nat.add_assoc]
    exact Rings.start_stored _ _ _ _
  · simp only [start,Cost.bind,Cost.add,frame,Trie.alloc_cost,Rings.start_cost]
    omega

theorem Spec.more (a : Spec M N h cap s l) (u i : ℕ) :
    Spec M N h (cap+1) (Buckets.more i (u,s)).1.2 l := by
  have eq (x : Item k) (hx : x ∈ l) : name (Trie.longer s.1).1 h x = name s.1 h x :=
    Format.stable a.valid (Trie.extends_more _) (a.active _ hx)
  refine ⟨a.roots,a.valid.more,?_,a.ring.more.rename eq⟩
  intro x hx
  exact (eq x hx).symm ▸ a.active _ hx

theorem Spec.reserve (a : Spec M N h cap s l) (n : ℕ) :
    Spec M N h (cap+n) (Buckets.reserve (n,s)).1 l ∧
    (Buckets.reserve (n,s)).1.1.1 = s.1.1 ∧ (Buckets.reserve (n,s)).2 = 23*n+1 := by
  have aux (t : ℕ) :
      let b := loop n Buckets.more (t,s)
      Spec M N h (cap+n) b.1.2 l ∧ b.1.2.1.1 = s.1.1 ∧ b.2 = 23*n+1 := by
    induction n with
    | zero => exact ⟨a,rfl,rfl⟩
    | succ n ih =>
      rw [loop_succ]
      let z := loop n Buckets.more (t,s)
      refine ⟨ih.1.more z.1.1 n,ih.2.1,?_⟩
      have cost : z.2 = 23*n+1 := ih.2.2
      change z.2+21+2 = 23*(n+1)+1
      omega
  exact aux n

end GMP.Queries.Keys.Buckets
