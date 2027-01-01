import FastLDMI.Arms.TJ.Cull.Split

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

def range (A : Finset I) (φ : I → I) (s t w L J : Finset I) :=
  fresh A φ s t w ∪ (L \ J)

theorem Partition.expand (p : Partition i (fresh A φ s t w) (fresh A φ G H U)
    (fresh A φ Z R J)) {X Y W : Finset I}
    (x : W ⊆ X) (y : Y ⊆ W) (a : A ⊆ Y) (e : i ∈ A) :
    Partition i (range A φ s t w X W) (range A φ G H U W Y) (range A φ Z R J X Y) := by
  have z {s t w : Finset I} : fresh A φ s t w ⊆ Y :=
    fun _ g => a (mem_roots.mp (mem_fresh.mp g).1).1
  simp only [range]
  refine ⟨?_,?_,?_,insert_subset ?_ ?_⟩
  · exact fun g => (mem_union.mp g).elim p.left (fun u => (mem_sdiff.mp u).2 (y (a e)))
  · exact fun g => (mem_union.mp g).elim p.right (fun u => (mem_sdiff.mp u).2 (a e))
  · apply disjoint_left.mpr
    intro j g h
    rcases mem_union.mp g with v|v <;> rcases mem_union.mp h with u|u
    · exact disjoint_left.mp p.disjoint v u
    · exact (mem_sdiff.mp u).2 (z v)
    · exact (mem_sdiff.mp v).2 (y (z u))
    exact (mem_sdiff.mp v).2 (mem_sdiff.mp u).1
  · exact mem_union_left _ (p.union (mem_insert_self _ _))
  intro j g
  rcases mem_union.mp g with v|v <;> rcases mem_union.mp v with u|u
  · exact mem_union_left _ (p.union (mem_insert_of_mem (mem_union_left _ u)))
  · exact mem_union_right _ ((sdiff_subset_sdiff Subset.rfl y) u)
  · exact mem_union_left _ (p.union (mem_insert_of_mem (mem_union_right _ u)))
  exact mem_union_right _ ((sdiff_subset_sdiff x Subset.rfl) u)

theorem range_tap (u : i ∈ L) (g : i ∉ A) (h : J ⊆ L.erase i) :
    i ∉ range A φ s t w (L.erase i) J ∧
      insert i (range A φ s t w (L.erase i) J) ⊆ range A φ s t w L J := by
  refine ⟨fun k => (mem_union.mp k).elim
    (fun v => g (mem_roots.mp (mem_fresh.mp v).1).1)
    (fun v => notMem_erase _ _ (mem_sdiff.mp v).1),?_⟩
  exact insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨u,fun e => notMem_erase _ _ (h e)⟩))
    (union_subset_union Subset.rfl (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl))

end Cull

end
end FastLDMI.Arms.TJ
