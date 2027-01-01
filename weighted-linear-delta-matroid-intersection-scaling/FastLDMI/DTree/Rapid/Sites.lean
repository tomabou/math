import FastLDMI.DTree.Rapid.Clip

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # The live coordinates required by a batch

Two exchange slots are accompanied by every alternative of each
child on the list. These sets are used for specification only. Their
actual masks will be produced by explicit scans and scatter writes.
-/

def twins (T R : Type) [DecidableEq T] [DecidableEq R] (i : I) :=
  ({old T R i,fresh T R i} : Finset (Slots T I R))

def zone (p : Online.Layout g T R) (i : I) :=
  twins T R i ∪ univ.image (coordinates T I (p.lookup i))

def swaps (T R : Type) [DecidableEq T] [DecidableEq R] (l : List I) :=
  l.toFinset.biUnion (twins T R)

def sites (p : Online.Layout g T R) (l : List I) :=
  l.toFinset.biUnion (zone p)

def load (g : V → I) (i : I) := 2 + Fintype.card (Part g i)

def mass (g : V → I) (l : List I) := (l.map (load g)).sum

omit [DecidableEq V] [Fintype I] [Fintype T] [Fintype R] in
theorem sites_at (p : Online.Layout g T R) (n : j ∈ l) :
    old T R j ∈ sites p l ∧ fresh T R j ∈ sites p l ∧
      ∀ i, coordinates T I (p.lookup j) i ∈ sites p l := by
  have h := List.mem_toFinset.mpr n
  exact ⟨mem_biUnion.mpr ⟨j,h,mem_union_left _ (mem_insert_self ..)⟩,
    mem_biUnion.mpr ⟨j,h,mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩,
    fun i => mem_biUnion.mpr ⟨j,h,mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩⟩

omit [DecidableEq V] [Fintype I] [Fintype T] [Fintype R] in
theorem sites_le (p : Online.Layout g T R) (l : List I) (h : l.Nodup) :
    (sites p l).card ≤ mass g l := by
  unfold sites mass
  rw [← Index.list_sum _ h]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  have y : (twins T R i).card ≤ 2 := by simp [twins,old,Slots.fresh]
  exact (card_union_le ..).trans (Nat.add_le_add y (card_image_le.trans card_univ.le))

omit [Fintype I] [Fintype T] [Fintype R] in
theorem disjoint_swaps (T R : Type) [DecidableEq T] [DecidableEq R] (u : l₁.Disjoint l₂) :
    Disjoint (swaps T R l₁) (swaps T R l₂) := by
  rw [disjoint_left]
  intro i a b
  obtain ⟨j,h,v⟩ := mem_biUnion.mp a
  obtain ⟨k,w,t⟩ := mem_biUnion.mp b
  have n : j ≠ k := fun e => u (List.mem_toFinset.mp h) (List.mem_toFinset.mp (e.symm ▸ w))
  simp [twins,old,arm,Slots.fresh] at v t
  rcases v with rfl|rfl <;> simp [n] at t

omit [Fintype I] [Fintype T] [Fintype R] in
theorem swaps_append (T R : Type) [DecidableEq T] [DecidableEq R] (u : l₁.Disjoint l₂) :
    swaps T R (l₁ ++ l₂) = swaps T R l₁ ∆ swaps T R l₂ := by
  rw [symmDiff_eq_union (disjoint_swaps T R u)]
  simp [swaps,union_biUnion]

omit [DecidableEq V] [Fintype I] [Fintype T] [Fintype R] in
theorem swaps_le (p : Online.Layout g T R) (l : List I) : swaps T R l ⊆ sites p l := by
  intro i h
  obtain ⟨j,y,v⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨j,y,mem_union_left _ v⟩

omit [DecidableEq V] [Fintype I] [Fintype T] [Fintype R] in
theorem sites_append (p : Online.Layout g T R) (l₁ l₂ : List I) :
    sites p (l₁++l₂) = sites p l₁ ∪ sites p l₂ := by simp [sites,union_biUnion]

omit [DecidableEq V] [Fintype I] [Fintype T] [Fintype R] in
theorem sites_tail (p : Online.Layout g T R) (j : I) (l : List I) :
    sites p l ⊆ sites p (j::l) := by
  rw [show j::l = [j]++l from rfl,sites_append]
  exact subset_union_right

end Rapid

end
end FastLDMI.DTree
