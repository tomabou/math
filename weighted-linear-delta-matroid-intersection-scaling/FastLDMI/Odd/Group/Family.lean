import FastLDMI.Odd.Group.Selection

/-!
# Semantic interface of a laminar request table
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

structure Family (P : Problem K d p) : Prop where
  alt : Alt P.matrix
  laminar : ∀ i j, mask (P.sets i) ⊆ mask (P.sets j) ∨
    mask (P.sets j) ⊆ mask (P.sets i) ∨ Disjoint (mask (P.sets i)) (mask (P.sets j))
  lines : ∀ i, BorderedLine P.matrix (mask (P.sets i)) (P.rows i)

structure Sorted (P : Problem K d p) : Prop where
  alt : Alt P.matrix
  ordered : Ordered P.sets
  lines : ∀ i, BorderedLine P.matrix (mask (P.sets i)) (P.rows i)

def key (S : Fin p → Flags d) (i : Fin p) : Fin (d+1) :=
  ⟨(mask (S i)).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem Family.sort (a : Family P) {h : Fin p → Fin p}
    (b : Monotone (key P.sets ∘ h)) : Sorted (P.slice h) := by
  refine ⟨a.alt,fun i j e => ?_,fun i => a.lines _⟩
  rcases a.laminar (h i) (h j) with y|y|y
  · exact .inl y
  · have u := eq_of_subset_of_card_le y (show (mask (P.sets (h i))).card ≤
        (mask (P.sets (h j))).card from b e)
    exact .inl (subset_of_eq u.symm)
  · exact .inr y

theorem Sorted.valid (a : Sorted P) (j : Fin p) :
    (P.slice (rows (leader P.sets) j).index).Valid := by
  let l := leader P.sets
  refine ⟨a.alt,fun i k h => ?_,fun i => a.lines _⟩
  exact a.ordered.chain (row_tag l j i) (row_tag l j k) (compact_mono _ h)

theorem Sorted.covers (a : Sorted P) (j : Fin p) :
    (P.slice (rows (leader P.sets) j).index).Covers (active P.sets (leader P.sets) j) := by
  intro i
  have t := a.ordered.selected ((rows (leader P.sets) j).index i)
  rw [row_tag (leader P.sets) j i] at t
  exact t

theorem recover_order {h r : Fin p → Fin p} {Y : Rect K p d} (v : (P.slice h).Gives Y)
    (a : ∀ i, h (r i) = i) : P.Gives (Y.submatrix r id) := by
  intro i
  obtain ⟨z,c,b,n,t⟩ := v (r i)
  change Border P.matrix (mask (P.sets (h (r i)))) (P.rows (h (r i))) z c at b
  change Y (r i) = response P.matrix (mask (P.sets (h (r i)))) (P.rows (h (r i))) z c at t
  rw [a] at b t
  exact ⟨z,c,b,n,t⟩

end
end FastLDMI.Odd.Group
