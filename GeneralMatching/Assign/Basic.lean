import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
補題 2,3,6,7 で使う有限な割当て。ここでの割当ての選択は証明専用。
計算する割当ては有向輸送で得る。
-/
namespace GM
open Finset
noncomputable section

abbrev Nodes := Finset ℕ
abbrev Link := ℕ → ℕ → Prop

structure Assign (A B : Nodes) (R : Link) (f : ℕ → ℕ) : Prop where
  maps : ∀ i ∈ A, f i ∈ B
  edge : ∀ i ∈ A, R i (f i)
  inj : Set.InjOn f (A : Set ℕ)

def vacant (A B : Nodes) (f : ℕ → ℕ) := B \ A.image f

open scoped Classical in
def nbr (A : Nodes) (R : Link) (J : Nodes) := A.filter fun a => ∃ b ∈ J, R a b

/-- Every neighbor in B of a member of S belongs to J. -/
def Trapped (B : Nodes) (R : Link) (S J : Nodes) :=
  ∀ a ∈ S, ∀ b ∈ B, R a b → b ∈ J

variable {A B H S J : Nodes} {R : Link} {f : ℕ → ℕ} {a b : ℕ}

@[simp] theorem mem_nbr : a ∈ nbr A R J ↔ a ∈ A ∧ ∃ b ∈ J, R a b := by
  classical
  exact mem_filter

@[simp] theorem mem_vacant : b ∈ vacant A B f ↔ b ∈ B ∧ b ∉ A.image f := mem_sdiff

theorem vacant_sub : vacant A B f ⊆ B := sdiff_subset

theorem nbr_sub : nbr A R J ⊆ A := by intro a ha; exact (mem_nbr.mp ha).1

namespace Assign

theorem image_sub (h : Assign A B R f) : A.image f ⊆ B := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact h.maps a ha

theorem count (h : Assign A B R f) : A.card ≤ B.card :=
  card_le_card_of_injOn _ (fun _ hi => h.maps _ hi) h.inj

theorem num (h : Assign A B R f) : (vacant A B f).card + A.card = B.card := by
  rw [vacant,card_sdiff_of_subset h.image_sub,card_image_of_injOn h.inj]
  exact Nat.sub_add_cancel h.count

theorem empty (B : Nodes) (R : Link) : Assign ∅ B R id := by
  exact ⟨by simp,by simp,Set.injOn_id _⟩

theorem part (h : Assign A B R f) (s : S ⊆ A) : Assign S B R f :=
  ⟨fun _ hi => h.maps _ (s hi),fun _ hi => h.edge _ (s hi),h.inj.mono s⟩

theorem hall (h : ∀ S ⊆ A, ∀ J ⊆ B, Trapped B R S J → S.card ≤ J.card) :
    ∃ f, Assign A B R f := by
  classical
  let t (a : A) := B.filter (R a)
  have hh : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let D := s.image (fun a : A => a.val)
    have hn : D.card = s.card := card_image_of_injOn (Subtype.val_injective.injOn)
    rw [← hn]
    apply h D
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact a.property
    · intro j hj
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp ha).1
    · intro i hi j hj e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hj,e⟩⟩
  obtain ⟨g,inj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let f i := if hi : i ∈ A then g ⟨i,hi⟩ else 0
  have eq (i) (hi : i ∈ A) : f i = g ⟨i,hi⟩ := dif_pos hi
  refine ⟨f,fun i hi => ?_,fun i hi => ?_,fun i hi j hj e => ?_⟩
  · rw [eq i hi]; exact (mem_filter.mp (hg ⟨i,hi⟩)).1
  · rw [eq i hi]; exact (mem_filter.mp (hg ⟨i,hi⟩)).2
  · rw [eq i hi,eq j hj] at e
    exact congrArg Subtype.val (inj e)

theorem replace (h : Assign A B R f) (ha : a ∈ A) (hb : b ∈ vacant A B f) (he : R a b) :
    let g := Function.update f a b
    Assign A B R g ∧ f a ∈ vacant A B g ∧ ∀ y ∈ vacant A B f, y ≠ b → y ∈ vacant A B g := by
  classical
  have out (i) (hi : i ∈ A) : f i ≠ b := fun e => (mem_vacant.mp hb).2 (mem_image.mpr ⟨i,hi,e⟩)
  dsimp only
  refine ⟨⟨fun i hi => ?_,fun i hi => ?_,fun i hi j hj eq => ?_⟩,?_,?_⟩
  · by_cases hx : i = a
    · subst i; rw [Function.update_self]; exact (mem_vacant.mp hb).1
    · rw [Function.update_of_ne hx]; exact h.maps _ hi
  · by_cases hx : i = a
    · subst i; rw [Function.update_self]; exact he
    · rw [Function.update_of_ne hx]; exact h.edge _ hi
  · by_cases hx : i = a <;> by_cases hy : j = a
    · exact hx.trans hy.symm
    · rw [hx,Function.update_self,Function.update_of_ne hy] at eq
      exact (out _ hj eq.symm).elim
    · rw [hy,Function.update_of_ne hx,Function.update_self] at eq
      exact (out _ hi eq).elim
    · rw [Function.update_of_ne hx,Function.update_of_ne hy] at eq
      exact h.inj hi hj eq
  · refine mem_vacant.mpr ⟨h.maps _ ha,fun hm => ?_⟩
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    by_cases hx : i = a
    · rw [hx,Function.update_self] at eq
      exact out _ ha eq.symm
    · rw [Function.update_of_ne hx] at eq
      exact hx (h.inj hi ha eq)
  · intro y hy ne
    refine mem_vacant.mpr ⟨(mem_vacant.mp hy).1,fun hm => ?_⟩
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    by_cases hx : i = a
    · rw [hx,Function.update_self] at eq
      exact ne eq.symm
    · rw [Function.update_of_ne hx] at eq
      exact (mem_vacant.mp hy).2 (mem_image.mpr ⟨i,hi,eq⟩)

end Assign
end
end GM
