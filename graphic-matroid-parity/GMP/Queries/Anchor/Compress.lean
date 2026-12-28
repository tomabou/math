import GMP.Queries.Anchor.Identify

/-!
# The set of vertex names at an opening

A single sorted permutation lists every endpoint twice per row
when the names are equal. The prefix table counts it just once.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open GMP.Structures.Generation (read)
open Ordered (Dense Correct Stores alphabet mem_alphabet)
open Keys (Bit)
open Keys.Index (addr_read addr_limit)

variable {A : Type} {d n h c : ℕ}

def terminal (r : Edge A d) (b : Bool) := if b then r.2.2.1 else r.2.1

def ends (v : Multiset (Edge A d)) :=
  (v.map (fun r => terminal r false)).toFinset ∪ (v.map (fun r => terminal r true)).toFinset

theorem mem_ends {k : ℕ} {v : Multiset (Edge A d)} :
    k ∈ ends v ↔ ∃ r ∈ v, ∃ b, terminal r b = k := by
  simp only [ends,Finset.mem_union,Multiset.mem_toFinset,Multiset.mem_map]
  constructor
  · rintro (⟨r,m,rfl⟩|⟨r,m,rfl⟩)
    · exact ⟨r,m,false,rfl⟩
    · exact ⟨r,m,true,rfl⟩
  · rintro ⟨r,m,b,rfl⟩
    cases b
    · exact .inl ⟨_,m,rfl⟩
    · exact .inr ⟨_,m,rfl⟩

def getEnd (blank : Edge A d) : Read (Array (Edge A d)) Ordered.Pair :=
  fun s =>
  Cost.bind (Cost.div s.2 2) fun j =>
  Cost.bind (read blank (s.1,j)) fun r =>
  Cost.bind (Cost.mod s.2 2) fun a =>
  branch (Cost.eq a 1) (fun _ => ret (r.2.2.1,0)) (fun _ => ret (r.2.1,0))

theorem getEnd_expr (a : Scalar Bit A) (z : Edge A d) : Expr Bit (getEnd z) := by
  certify_cost [Generation.read_expr (edge_scalar a d) z]

def convert (blank : Edge A d) (s : Array (Edge A d)) (i : ℕ) :=
  terminal (read blank (s,i/2)).1 (decide (i%2=1))

theorem getEnd_spec (blank : Edge A d) (s : Array (Edge A d)) (i : ℕ) :
    (getEnd blank (s,i)).1 = (convert blank s i,0) ∧ (getEnd blank (s,i)).2 ≤ 8 := by
  by_cases h : i%2 = 1 <;>
    simp [getEnd,Cost.bind,Cost.div,Cost.mod,branch,Cost.eq,ret,convert,terminal,h,Generation.read,Cost.read]

variable {blank : Edge A d} {s : Array (Edge A d)} {v : Multiset (Edge A d)}
  {w : Dense}

theorem convert_mem (l : collect (read blank) s n = v) {i : ℕ} (hi : i < n*2) :
    convert blank s i ∈ ends v := by
  apply mem_ends.mpr
  rw [← l]
  have j := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi
  exact ⟨_,collect_mem.mpr ⟨_,j,rfl⟩,_,rfl⟩

theorem every_end (l : collect (read blank) s n = v) {k : ℕ} (m : k ∈ ends v) :
    ∃ i < n*2, convert blank s i = k := by
  subst v
  obtain ⟨r,l,b,rfl⟩ := mem_ends.mp m
  obtain ⟨j,hj,rfl⟩ := collect_mem.mp l
  have h : b.toNat < 2 := by cases b <;> decide
  refine ⟨j*2+b.toNat,(addr_limit h j).trans_le (Nat.mul_le_mul_right _ hj),?_⟩
  rw [convert,addr_read h,Nat.add_comm (j*2),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  cases b <;> rfl

def index (blank : Edge A d) := Ordered.compress (getEnd blank)

theorem checked_index (a : Scalar Bit A) (z : Edge A d) : Checked Bit (index z) :=
  Ordered.compress_checked (getEnd_expr a z)

theorem index_spec (l : collect (read blank) s n = v) (fit : n*2+1 ≤ 2^h)
    (bound : ∀ k ∈ ends v, k < 2^h) :
    let r := index blank ((n*2,h),s)
    r.1.1 = s ∧ Correct r.1.2 ∧ Ordered.bits r.1.2.1 = h ∧
      alphabet r.1.2.1 = ends v ∧ r.2 ≤ (n*2+1)*(Ordered.cost h 8+30) := by
  obtain ⟨e,g,a,tm⟩ := Ordered.compress_spec (getKey := getEnd blank)
    (g := fun i => (convert blank s i,0))
    (fun i _ => getEnd_spec blank s i) fit (fun i hi => bound _ (convert_mem l hi))
  refine ⟨e,a,g.scalar,?_,tm⟩
  unfold index
  ext k
  rw [mem_alphabet]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj,z⟩ := g.origin hi
    unfold Ordered.value
    rw [z]
    exact convert_mem l hj
  · intro m
    obtain ⟨j,hj,rfl⟩ := every_end l m
    obtain ⟨i,hi,z⟩ := g.recordAt hj
    exact ⟨i,g.size.symm ▸ hi,congrArg Prod.fst z⟩

end GMP.Queries.Anchor
