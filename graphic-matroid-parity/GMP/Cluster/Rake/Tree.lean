import GMP.Cluster.Rooted
import Mathlib.Data.Finset.Card

/-!
# The current rooted tree of active clusters

In a round, slot x represents the cluster on the edge entering a
vertex. The root slot represents the dummy edge at the top. Children
have larger slots. When an edge is removed, its children are moved
up to its parent's slot.
-/

namespace GMP.Cluster.Rake

open Finset

abbrev Stub := ℕ × ℕ × ℕ
abbrev Slots := ℕ → Stub

namespace Stub

def id (s : Stub) := s.1
def left (s : Stub) := s.2.1
def right (s : Stub) := s.2.2

def has (s : Stub) (y : ℕ) := 0 < y ∧ (y = s.left ∨ y = s.right)

def consistent (s : Stub) :=
  0 < s.right → 0 < s.left ∧ s.left ≠ s.right

end Stub

abbrev Live (a : Slots) (x : ℕ) := 0 < (a x).id
def Child (a : Slots) (x y : ℕ) := Live a x ∧ (a x).has y

structure Arbor (N : ℕ) (a : Slots) : Prop where
  root : Live a 1
  bound : ∀ x, Live a x → Valid N x
  aligned : ∀ x, Live a x → (a x).consistent
  below : ∀ x y, Child a x y → x < y ∧ Live a y
  above : ∀ y, Live a y → 1 < y → ∃ x, Child a x y
  unique : ∀ x z y, Child a x y → Child a z y → x = z

structure Indexed (N c : ℕ) (a : Slots) : Prop extends Arbor N a where
  cap : ∀ x, Live a x → (a x).id ≤ c
  injective : ∀ x, Live a x → ∀ y, Live a y → (a x).id = (a y).id → x = y

def vertices (N : ℕ) (a : Slots) := (Icc 1 N).filter (Live a)
def count (N : ℕ) (a : Slots) := (vertices N a).card

structure Legal (a : Slots) (x y : ℕ) : Prop where
  child : Child a x y
  leaf : (a x).right ≠ 0 → (a y).left = 0

def sibling (s : Stub) (y : ℕ) := if s.left = y then s.right else s.left

def replace (a : Slots) (x y i : ℕ) : Stub :=
  if (a x).right = 0 then (i,(a y).left,(a y).right)
  else (i,sibling (a x) y,0)

def change (a : Slots) (x y i : ℕ) : Slots :=
  fun z => if z = x then replace a x y i else if z = y then (0,0,0) else a z

variable {N c i x y z w : ℕ} {a : Slots}

theorem Arbor.member (h : Arbor N a) : x ∈ vertices N a ↔ Live a x :=
  mem_filter.trans (and_iff_right_of_imp fun pos => mem_Icc.mpr (h.bound x pos))

theorem Arbor.left (h : Arbor N a) (live : Live a x) (pos : 0 < (a x).left) :
    x < (a x).left ∧ Live a (a x).left := h.below _ _ ⟨live,pos,.inl rfl⟩

theorem Arbor.right (h : Arbor N a) (live : Live a x) (pos : 0 < (a x).right) :
    x < (a x).right ∧ Live a (a x).right := h.below _ _ ⟨live,pos,.inr rfl⟩

theorem Arbor.no_right (h : Arbor N a) (live : Live a x) (eq : (a x).left = 0) :
    (a x).right = 0 := by
  by_contra! ne
  exact (h.aligned x live (Nat.pos_of_ne_zero ne)).1.ne' eq

theorem Arbor.no_child (h : Arbor N a) (zero : (a x).left = 0) (p : Child a x y) : False := by
  have r := h.no_right p.1 zero
  rcases p.2 with ⟨pos,e|e⟩ <;> omega

theorem Arbor.sibling (h : Arbor N a) (p : Child a x y) (ne : (a x).right ≠ 0) :
    Child a x (sibling (a x) y) ∧ sibling (a x) y ≠ y ∧
    ∀ z, Child a x z → z ≠ y → z = sibling (a x) y := by
  have pos := Nat.pos_of_ne_zero ne
  obtain ⟨l,diff⟩ := h.aligned _ p.1 pos
  have either := p.2.2
  unfold Rake.sibling
  split
  · refine ⟨⟨p.1,pos,.inr rfl⟩,by omega,?_⟩
    intro z child nz
    rcases child.2.2 with eq|eq <;> omega
  refine ⟨⟨p.1,l,.inl rfl⟩,by omega,?_⟩
  intro z child nz
  rcases child.2.2 with eq|eq <;> omega

theorem changed (a : Slots) (x y i : ℕ) : change a x y i x = replace a x y i :=
  ite_eq_left rfl

theorem unchanged (nx : z ≠ x) (ny : z ≠ y) : change a x y i z = a z := by
  simp [change,nx,ny]

theorem replace_id (a : Slots) (x y i : ℕ) : (replace a x y i).id = i := by
  unfold replace
  split <;> rfl

theorem Arbor.live_change (h : Arbor N a) (p : Legal a x y) (pos : 0 < i) (z : ℕ) :
    Live (change a x y i) z ↔ Live a z ∧ z ≠ y := by
  have ne := (h.below _ _ p.child).1.ne
  by_cases nx : z = x
  · subst z
    rw [and_iff_left ne,iff_true_intro p.child.1]
    exact iff_true_intro (by rw [Live,changed,replace_id]; exact pos)
  by_cases ny : z = y
  · subst z
    simp [Live,change,nx,Stub.id]
  rw [and_iff_left ny]
  exact iff_of_eq (congrArg (fun s => 0 < Stub.id s) (unchanged nx ny))

end GMP.Cluster.Rake
