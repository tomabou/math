import NR53.SpinRoot

/-! P.18.3. A child-internal basis change commutes with taking the off-child blocks. The ambient coordinate type includes positions outside a given node. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Contacts
open Matrix Finset Skew
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {M N A B K : Matrix I I F} {r : I → I → Prop}

section

def mask (r : I → I → Prop) (K : Matrix I I F) : Matrix I I F := by
  classical
  exact Matrix.of fun i j => if r i j then K i j else 0

def Respects (r : I → I → Prop) (M : Matrix I I F) :=
  ∀ a i b j, M a i ≠ 0 → M b j ≠ 0 → (r a b ↔ r i j)

end

/-! Simultaneous existence and uniqueness of all local contacts. A pair of axes belongs to its unique lowest common ancestor, if the axes lie in distinct leaves. -/
section
variable [Fintype H] {R : H → I → I → Prop} {L U : H → Matrix I I F}

section

structure Cover (R : H → I → I → Prop) (L : H → Matrix I I F) (K : Matrix I I F) : Prop where
  disjoint : ∀ x y i j, R x i j → R y i j → x=y
  covers : ∀ i j, K i j ≠ 0 → ∃ x, R x i j
  localMap : ∀ x, Respects (R x) (L x)
  unit : ∀ x, IsUnit (L x)

namespace Cover
variable (h : Cover R L K)
include h

end Cover

end

/-! For a laminar family, the first node containing both leaves is unique. Distinct child blocks can therefore be recovered without replaying a chain of corrections. -/
section
variable {S : H → Finset I}

def first (S : H → Finset I) (x : H) (i j : I) :=
  i ∈ S x ∧ j ∈ S x ∧ ∀ y, S y ⊂ S x → i ∈ S y → j ∉ S y

structure Tree (S : H → Finset I) : Prop where
  inject : Function.Injective S
  nested : ∀ x y i, i ∈ S x → i ∈ S y → S x ⊆ S y ∨ S y ⊆ S x
  top : ∃ x, S x = univ

namespace Tree
variable (h : Tree S)
include h

omit [Fintype H] [DecidableEq I] in
theorem unique (x y : H) (i j : I) (a : first S x i j) (b : first S y i j) : x=y := by
  apply h.inject
  rcases h.nested x y i a.1 b.1 with e|e
  · exact Subset.antisymm e (by
      by_contra m
      exact b.2.2 x ⟨e,m⟩ a.1 a.2.1)
  · exact Subset.antisymm (by
      by_contra m
      exact a.2.2 y ⟨e,m⟩ b.1 b.2.1) e

end Tree

end

end

end NR53.Contacts
