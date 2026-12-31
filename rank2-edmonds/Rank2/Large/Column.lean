import Rank2.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank functions of finite sets of labelled columns. We keep the labels
when passing to a quotient, so a label can become a loop. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset Module

variable {E : Type} [DecidableEq E]

structure Ground (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  size : ∀ A, r A ≤ A.card
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  submod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

namespace Ground
variable (G : Ground E)
@[simp] theorem empty : G.r ∅ = 0 := Nat.eq_zero_of_le_zero (G.size ∅)

theorem union_le (A B : Finset E) : G.r (A ∪ B) ≤ G.r A + G.r B :=
  (Nat.le_add_right ..).trans (G.submod A B)

theorem cut_le (A B : Finset E) : G.r A ≤ G.r (A ∩ B) + (A \ B).card := by
  have h := G.union_le (A ∩ B) (A \ B)
  have he : A ∩ B ∪ A \ B = A := by ext; simp; tauto
  rw [he] at h
  exact h.trans (Nat.add_le_add_left (G.size _) _)

theorem diff_le (A B : Finset E) : G.r (A ∪ B) ≤ G.r A + (B \ A).card := by
  have h := G.union_le A (B \ A)
  rw [union_sdiff_self_eq_union] at h
  exact h.trans (Nat.add_le_add_left (G.size _) _)

/-- Marginal gain on adjoining a set of columns (matroid contraction). -/
def contract (A : Finset E) : Ground E where
  r S := G.r (A ∪ S) - G.r A
  size S := Nat.sub_le_iff_le_add'.mpr ((G.union_le A S).trans (Nat.add_le_add_left (G.size _) _))
  mono h := Nat.sub_le_sub_right (G.mono (union_subset_union (fun _ hx => hx) h)) _
  submod S T := by
    have h := G.submod (A ∪ S) (A ∪ T)
    rw [union_union_union_comm,union_idempotent,← union_inter_distrib_left] at h
    have h₁ := G.mono (subset_union_left (s₁ := A) (s₂ := S))
    have h₂ := G.mono (subset_union_left (s₁ := A) (s₂ := T))
    have h₃ := G.mono (subset_union_left (s₁ := A) (s₂ := S ∩ T))
    have h₄ := G.mono (subset_union_left (s₁ := A) (s₂ := S ∪ T))
    omega

theorem contract_add (A S : Finset E) : (G.contract A).r S + G.r A = G.r (A ∪ S) :=
  Nat.sub_add_cancel (G.mono subset_union_left)

theorem contract_le (A S : Finset E) : (G.contract A).r S ≤ G.r S := by
  have := G.contract_add A S
  have := G.union_le A S
  omega

theorem contract_anti {A B : Finset E} (h : A ⊆ B) (S : Finset E) :
    (G.contract B).r S ≤ (G.contract A).r S := by
  have h₁ := G.submod (A ∪ S) B
  have h₂ := G.mono (show A ⊆ (A ∪ S) ∩ B from subset_inter subset_union_left h)
  rw [union_right_comm, union_eq_right.mpr h] at h₁
  have := G.contract_add A S
  have := G.contract_add B S
  omega

def Good (A : Finset E) := G.r A = A.card

@[simp] theorem empty_good : G.Good ∅ := by simp [Good]

variable {G} {A B S : Finset E}

lemma Good.sub (ha : G.Good A) (h : S ⊆ A) : G.Good S := by
  have hc := G.cut_le A S
  rw [inter_eq_right.mpr h,ha] at hc
  exact (G.size S).antisymm (by have := card_sdiff_add_card_eq_card h; omega)

lemma Good.up (ha : G.Good A) (hs : (G.contract A).Good S) :
    G.Good (A ∪ S) ∧ Disjoint A S := by
  have hc := G.contract_add A S
  rw [hs,ha] at hc
  have := G.size (A ∪ S)
  have := card_union_add_card_inter A S
  exact ⟨by unfold Good; omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

lemma Good.extend (ha : G.Good A) (h : A ⊆ B) (hs : (G.contract B).Good S) :
    G.Good (A ∪ S) ∧ Disjoint A S :=
  ha.up ((G.contract A).size S |>.antisymm ((le_of_eq hs.symm).trans (G.contract_anti h S)))

lemma Good.original (hs : (G.contract A).Good S) : G.Good S :=
  (G.size S).antisymm ((le_of_eq hs.symm).trans (G.contract_le A S))

lemma Good.contract_cut (ha : G.Good A) :
    A.card ≤ G.r B + (G.contract B).r (A \ B) := by
  have hc := G.contract_add B (A \ B)
  rw [union_sdiff_self_eq_union] at hc
  have := G.mono (subset_union_right (s₁ := B) (s₂ := A))
  rw [ha] at this
  omega

end Ground

section Columns
variable {K I : Type} [Field K] [Fintype I] (A : Matrix I E K)
open Matrix Submodule

def space (S : Finset E) := span K (A.col '' (S : Set E))

omit [DecidableEq E] [Fintype I] in
theorem space_rank (S : Finset E) :
    finrank K (space A S) = (A.submatrix id ((↑) : S → E)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have he : Set.range (A.submatrix id ((↑) : S → E)).col = A.col '' (S : Set E) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩, rfl⟩
  rw [he]
  rfl

omit [DecidableEq E] [Fintype I] in
theorem space_mono {S T : Finset E} (h : S ⊆ T) : space A S ≤ space A T :=
  span_mono (Set.image_mono (show (S : Set E) ⊆ T from h))

omit [Fintype I] in
theorem space_union (S T : Finset E) : space A (S ∪ T) = space A S ⊔ space A T := by
  simp only [space, coe_union, Set.image_union, span_union]

def cols : Ground E where
  r S := finrank K (space A S)
  size S := by
    rw [space_rank]
    simpa using rank_le_card_width (A.submatrix id ((↑) : S → E))
  mono h := Submodule.finrank_mono (space_mono A h)
  submod S T := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (space A S) (space A T)
    rw [space_union,← h]
    exact Nat.add_le_add_left (Submodule.finrank_mono
      (le_inf (space_mono A inter_subset_left) (space_mono A inter_subset_right))) _

theorem cols_r (S : Finset E) :
    (cols A).r S = (A.submatrix id ((↑) : S → E)).rank := space_rank A S

end Columns

end Rank2.Large

