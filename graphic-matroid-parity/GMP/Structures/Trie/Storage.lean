import GMP.Structures.Rings
import Mathlib.Data.Nat.Basic

/-!
# A binary trie on scalar cells

There can be several roots. The value zero is a null reference at
which both children are null. To add a missing edge, take the next
unused index. Existing keys keep their indices. No initialization of
an exponential address space is used.
-/

namespace GMP.Structures.Trie

open GMP.Cost

abbrev Storage := ℕ × Array ℕ

def birth (x : ℕ × ℕ) : Run Storage :=
  let z := extend x x.2 0
  ((z.1.1.1,z.1.2),z.2)

def allocRoots (s : ℕ × ℕ) : Run Storage :=
  Cost.bind (Cost.add s.2 1) fun t =>
  Cost.bind (Cost.mul 2 t) fun n =>
  birth (s.1,n)

def atAddr (s : Storage) (i : ℕ) := Rings.atIndex s.2 i

def child (s : Storage) (i b : ℕ) := atAddr s (2*i+b)

structure Valid (s : Storage) (cap : ℕ) : Prop where
  length : s.2.size = 2*(cap+1)
  space : s.1 ≤ cap
  limit : ∀ i, atAddr s i ≤ s.1
  address : ∀ i, 0 < atAddr s i → 2 ≤ i ∧ i < 2*(s.1+1)
  unique : ∀ i j, 0 < atAddr s i → atAddr s i = atAddr s j → i = j

def Extends (s t : Storage) : Prop :=
  s.1 ≤ t.1 ∧ ∀ i, 0 < atAddr s i → atAddr t i = atAddr s i

variable {s t r : Storage} {cap i b : ℕ}

theorem Extends.refl (s : Storage) : Extends s s := ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.trans (u : Extends s t) (v : Extends t r) : Extends s r := by
  refine ⟨Nat.le_trans u.1 v.1,?_⟩
  intro i h
  exact (v.2 i ((u.2 i h).symm ▸ h)).trans (u.2 i h)

section
variable {F : Type} [Field F] [DecidableEq F]

theorem birth_checked : Checked F birth := by certify_cost
theorem alloc_checked : Checked F allocRoots := by
  certify_cost [birth_checked (F := F)]

end

theorem alloc_cost (n cap : ℕ) : (allocRoots (n,cap)).2 = 11+6*cap := by
  simp only [allocRoots,Cost.bind,Cost.add,Cost.mul,birth,extend,alloc]
  omega

theorem alloc_empty (n cap i : ℕ) : atAddr (allocRoots (n,cap)).1 i = 0 := by
  simp only [allocRoots,Cost.bind,Cost.add,Cost.mul,birth,extend,alloc,atAddr,Rings.atIndex]
  by_cases e : i < 2*(cap+1) <;> simp [e]

theorem alloc_valid (h : i ≤ cap) : Valid (allocRoots (i,cap)).1 cap := by
  exact ⟨Array.size_replicate,h,fun x => by rw [alloc_empty]; exact Nat.zero_le _,
    fun x y => by rw [alloc_empty] at y; omega,
    fun x _ y => by rw [alloc_empty] at y; omega⟩

theorem Valid.null (v : Valid s cap) (hb : b < 2) : child s 0 b = 0 := by
  by_contra h
  have := v.address _ (Nat.pos_of_ne_zero h)
  omega

def grow (s : Storage) (i : ℕ) : Storage :=
  (s.1+1,s.2.setIfInBounds i (s.1+1))

theorem Valid.new_cell (v : Valid s cap) (hi : i < 2*(s.1+1)) (j : ℕ) :
    atAddr (grow s i) j = if j = i then s.1+1 else atAddr s j := by
  have a := v.length
  have z := v.space
  exact Rings.set_index s.2 _ _ _ (by omega)

theorem Valid.grow (v : Valid s cap) (free : s.1 < cap)
    (lo : 2 ≤ i) (hi : i < 2*(s.1+1)) (e : atAddr s i = 0) :
    Valid (grow s i) cap ∧ Extends s (grow s i) := by
  have ne (j : ℕ) (hj : 0 < atAddr s j) : j ≠ i := fun h => by subst j; omega
  refine ⟨⟨by simp [Trie.grow,v.length],free,?_,?_,?_⟩,⟨Nat.le_succ _,?_⟩⟩
  · intro j
    rw [v.new_cell hi]
    have := v.limit j
    change _ ≤ s.1+1
    split <;> omega
  · intro j h
    rw [v.new_cell hi] at h
    change 2 ≤ j ∧ j < 2*(s.1+1+1)
    by_cases k : j = i
    · omega
    rw [ite_eq_right k] at h
    have := v.address j h
    omega
  · intro j k h eq
    rw [v.new_cell hi] at h eq
    rw [v.new_cell hi] at eq
    have := v.limit j
    have := v.limit k
    split_ifs at * <;> first | omega | exact v.unique _ _ h eq
  · intro j h
    rw [v.new_cell hi,ite_eq_right (ne _ h)]

end GMP.Structures.Trie
