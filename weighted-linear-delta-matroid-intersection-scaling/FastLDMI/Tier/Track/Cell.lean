import FastLDMI.Tier.Track.Potential

/-! # Budget increments under a strict merge of marked cells -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

variable {c x y d : ℤ} {M : ℕ} {C S₀ : Finset V} {m m' : V → V} {w : V → ℤ}

structure Merge (m m' : V → V) (C : Finset V) (h : V) : Prop where
  fixed : ∀ i, m (m i) = m i
  scope : ∀ i, i ∈ C ↔ m' i = h
  outside : ∀ i, i ∉ C → m i = m' i
  finer : ∀ i j, m i = m j → m' i = m' j
  split : ∃ i ∈ C, ∃ j ∈ C, m i ≠ m j

def gains (M : ℕ) (m m' : V → V) (i : V) := reserve M m' i - reserve M m i

namespace Merge
variable (b : Merge m m' C h)
include b

theorem before (a : i ∈ C) : cell m i ⊆ C := fun j u =>
  (b.scope j).mpr ((b.finer _ _ (mem_cell.mp u)).symm.trans ((b.scope i).mp a))

theorem after (a : i ∈ C) : cell m' i = C := by
  ext j
  rw [mem_cell,b.scope,(b.scope i).mp a,eq_comm]

theorem strict (a : i ∈ C) : cell m i ⊂ C := by
  refine ⟨b.before a,fun e => ?_⟩
  obtain ⟨u,g,v,k,d⟩ := b.split
  exact d ((mem_cell.mp (e g)).symm.trans (mem_cell.mp (e k)))

theorem more (a : i ∈ C) : (cell m i).card < C.card := card_lt_card (b.strict a)

theorem upward (i : V) : cell m i ⊆ cell m' i := fun j u =>
  mem_cell.mpr (b.finer _ _ (mem_cell.mp u))

theorem reserve_le (M : ℕ) (i : V) : reserve M m i ≤ reserve M m' i :=
  min_le_min_left _ (card_le_card (b.upward i))

theorem outside_cell (a : i ∉ C) : cell m' i = cell m i := by
  apply Subset.antisymm _ (b.upward _)
  intro j t
  have d : j ∉ C := fun e => a ((b.scope i).mpr ((mem_cell.mp t).trans ((b.scope j).mp e)))
  rw [mem_cell,b.outside _ a,b.outside _ d]
  exact mem_cell.mp t

theorem outside_hub (a : i ∉ C) : m i ∉ C := fun e =>
  a ((b.scope _).mpr ((b.finer _ _ (b.fixed i)).symm.trans ((b.scope _).mp e)))

theorem gain (s : C.card < M) (a : i ∈ C) :
    gains M m m' i = C.card - (cell m i).card := by
  rw [gains,reserve,reserve,b.after a,min_eq_right s.le,min_eq_right ((b.more a).trans s).le]

theorem one (s : C.card < M) (a : i ∈ D ∩ C) :
    C.card - (cell m i).card ≤ ∑ j ∈ D, gains M m m' j := by
  rw [← b.gain s (mem_inter.mp a).2]
  exact single_le_sum (fun j _ => Nat.zero_le _) (mem_inter.mp a).1

theorem two (s : C.card < M) (a : i ∈ D ∩ C) (u : ¬ D ∩ C ⊆ cell m i) :
    C.card ≤ ∑ j ∈ D, gains M m m' j := by
  obtain ⟨j,w,n⟩ := not_subset.mp u
  have d := mt mem_cell.mpr n
  have y := (card_union_of_disjoint (cell_disjoint d)).symm.le.trans
    (card_le_card (union_subset (b.before (mem_inter.mp a).2) (b.before (mem_inter.mp w).2)))
  let z : Finset V := {i,j}
  have b₀ : z ⊆ D := insert_subset (mem_inter.mp a).1 (singleton_subset_iff.mpr (mem_inter.mp w).1)
  apply le_trans _ (sum_le_sum_of_subset b₀)
  rw [show z = _ from rfl,sum_pair (ne_of_apply_ne m d),
    b.gain s (mem_inter.mp a).2,b.gain s (mem_inter.mp w).2]
  omega

end Merge


end
end FastLDMI.Tier.Track
