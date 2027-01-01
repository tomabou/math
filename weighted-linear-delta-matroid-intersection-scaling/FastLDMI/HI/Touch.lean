import FastLDMI.HI.Overlay

/-!
# Bounds on the numbers of touched rows
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R]
    {B C : Board T I R K} {H X : Finset (V T I R)}
    {b r c g : V T I R} {M : Mat (V T I R) K} {j : R}

theorem Sparse.rows (s : Sparse B C H X b r c g) :
    (insRows B.matrix H b r c).card ≤ X.card + 2 := by
  have sub : insRows B.matrix H b r c ⊆ insert b (insert r X) := by
    intro y m
    rcases (mem_filter.mp m).2 with h|h|h|⟨k,u⟩
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl h)))
    · exact False.elim (h (s.ins.alt.diag _))
    exact mem_insert_of_mem (mem_insert_of_mem (s.touched _ k u))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ (card_insert_le ..)))

theorem Thin.rows (a : Alt M) (thin : Thin M j) :
    (stripRows M (bud j) (tip j)).card ≤ 4 := by
  obtain ⟨g,h,s⟩ := thin
  have sub : stripRows M (bud j) (tip j) ⊆ ({bud j,tip j,g,h} : Finset (V T I R)) := by
    intro y m
    simp only [mem_insert,mem_singleton]
    rcases (mem_filter.mp m).2 with h|h|e
    · exact .inl h
    · exact .inr (.inl h)
    exact (s y (a.flip e)).imp_right Or.inr
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  simp

end FastLDMI.HI
