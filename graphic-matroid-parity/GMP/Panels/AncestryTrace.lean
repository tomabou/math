import GMP.Panels.AncestryTree
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

/-!
# The Euler order implicit in the parent and sibling pointers

A token with first component true is the opening visit. The tour
contains exactly two visits to each index of the forest.
-/

namespace GMP.Panels.Ancestry

abbrev Token := Bool × ℕ
abbrev Word := List Token

namespace Tree

open Finset

variable {F : Tree} {x y k : ℕ} {side : Bool}

def kidsTo (F : Tree) (x limit : ℕ) : List ℕ :=
  (List.range limit).reverse.filter fun i => decide (0 < i ∧ F.parent i = x)

def kids (F : Tree) (x : ℕ) := F.kidsTo x F.size

theorem child_iff : y ∈ F.kids x ↔ F.Child x y := by
  simp only [kids,kidsTo,List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.valid,h.pos,h.tab⟩⟩

theorem kids_nodup (F : Tree) (x : ℕ) : (F.kids x).Nodup :=
  (List.nodup_reverse.mpr List.nodup_range).filter _

def walk (F : Tree) : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, x => (true,x) :: ((F.kids x).flatMap (F.walk k) ++ [(false,x)])

def tour (F : Tree) := F.walk (F.height+1) 0

theorem inside (m : (side,y) ∈ F.walk k x) : F.Below x y := by
  induction k generalizing x with
  | zero => simp [walk] at m
  | succ k ih =>
    simp only [walk,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_flatMap,
      Prod.mk.injEq] at m
    rcases m with ⟨_,rfl⟩|⟨z,member,path⟩|⟨_,rfl⟩
    · exact .here
    · exact (child_iff.mp member).below.trans (ih path)
    · exact .here

theorem inside_children (m : (side,y) ∈ (F.kids x).flatMap (F.walk k)) :
    F.rank x < F.rank y := by
  obtain ⟨z,e,m⟩ := List.mem_flatMap.mp m
  exact (child_iff.mp e).lt.trans_le (inside m).le

theorem reached (fuel : F.height < F.rank x+k) (vx : x < F.size)
    (path : F.Below x y) (side : Bool) : (side,y) ∈ F.walk k x := by
  induction k generalizing x with
  | zero => have := F.within _ vx; omega
  | succ k ih =>
    rw [walk]
    rcases path.first with rfl|⟨z,e,t⟩
    · cases side <;> simp
    have more : F.height < F.rank z+k := by have := e.lt; omega
    exact .tail _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨z,child_iff.mpr e,ih more e.valid t⟩))

theorem walk_nodup (F : Tree) (k x : ℕ) : (F.walk k x).Nodup := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    have no (side : Bool) : (side,x) ∉ (F.kids x).flatMap (F.walk k) :=
      fun m => (lt_irrefl _) (inside_children m)
    rw [walk,List.nodup_cons,List.nodup_append',List.nodup_flatMap]
    refine ⟨by simp [no],⟨fun i _ => ih i,?_⟩,by simp,?_⟩
    · apply (F.kids_nodup x).pairwise_of_forall_ne
      intro i hi j hj ne
      rintro ⟨s,y⟩ a b
      exact ne ((child_iff.mp hi).meet (child_iff.mp hj) (inside a) (inside b))
    · intro t m e
      rw [List.mem_singleton] at e
      exact no false (e ▸ m)

theorem tour_nodup (F : Tree) : F.tour.Nodup := F.walk_nodup _ _

theorem mem_tour : (side,y) ∈ F.tour ↔ y < F.size :=
  ⟨fun h => (inside h).right F.root,fun h => reached (by omega) F.root (F.all _ h) _⟩

theorem tour_length (F : Tree) : F.tour.length = 2*F.size := by
  have e : F.tour.toFinset = ({true,false} : Finset Bool) ×ˢ (range F.size) := by
    ext ⟨s,x⟩
    cases s <;> simp [mem_tour]
  rw [← List.toFinset_card_of_nodup F.tour_nodup,e,card_product,card_range]
  rfl

end Tree
end GMP.Panels.Ancestry
