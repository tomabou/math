import FastLDMI.HI.Find

/-!
# Advancing the rank cursor

The rows completed without a hit have no currently eligible contacts.
At the first hit the local visit or encounter lemma applies.
-/
namespace FastLDMI.HI
open LDMI Finset Sum
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] {B : Board T I R K} {d n lo : ℕ}
    {D : Directory (V T I R)} {u v i j : V T I R} {axis : Axis I}
    {A : Mat (Axes T I) K} {time : R → ℕ}
    [Fintype T] [Fintype I] [Fintype R]

namespace Indexed
variable (idx : Indexed B D)
include idx

theorem empty_row (quiet : ∀ r, lo ≤ r → r < n → B.slot d axis D r = none)
    (hu : u ∈ B.assigned) (low : lo ≤ B.rank u) (up : B.rank u < n) :
    B.row d axis D u = none := by
  simpa [Board.slot,idx.lookup _,hu] using quiet _ low up

theorem slide (fr : Forest B d) (s : Store A B time) (w : Window B d lo)
    (quiet : ∀ r, lo ≤ r → r < n → B.slot d axis D r = none) :
    Window B d n := by
  constructor
  · intro i hi j hj ne edge
    obtain ⟨a,b⟩ := w.cross _ hi _ hj ne edge
    refine ⟨a,fun eq => ?_⟩
    have lower := b eq
    by_contra! early
    rcases lt_trichotomy (B.rank i) (B.rank j) with lt|same|gt
    · exact fr.alt.flip edge (idx.quiet fr hj hi lt (by omega) ne.symm
        (idx.empty_row quiet hj (by omega) (by omega)))
    · exact ne (congrArg B.owner (idx.ranks same))
    exact edge (idx.quiet fr hi hj gt eq ne (idx.empty_row quiet hi (by omega) (by omega)))
  intro i hi j hj edge
  obtain ⟨a,b⟩ := w.unseen _ hi _ hj edge
  refine ⟨a,fun odd => ?_⟩
  by_contra! early
  have row := idx.empty_row quiet hi (b odd) early
  rw [Board.row,if_pos odd] at row
  have no (k : I) := Board.unvisited_none (seek_none row k (axis.contains k))
  rcases j with t|((k|r)|(k|r))
  · exact hj (mem_root.mpr (mem_univ _))
  · exact edge (no k (fun e => hj (mem_fst.mpr e))).1
  · exact fr.alt.flip edge ((s.spare r (fun e => hj (mem_bud.mpr e))).1 i)
  · exact edge (no k (fun e => hj (mem_snd.mpr e))).2
  · exact fr.alt.flip edge ((s.spare r (fun e => hj (mem_tip.mpr e))).2 i)

theorem test_none (fr : Forest B d) (s : Store A B time) (w : Window B d lo)
    (h : B.test d lo axis D (Fintype.card (V T I R)) = none) : Finished B d :=
  (idx.slide fr s w (fun _ l u => seek_none h _ (interval_mem.mpr ⟨l,u⟩))).finish idx.small

theorem test_some (fr : Forest B d) (s : Store A B time) (w : Window B d lo)
    {z : I ⊕ V T I R} (h : B.test d lo axis D (Fintype.card (V T I R)) = some (u,z)) :
    lo ≤ B.rank u ∧ Window B d (B.rank u) ∧
      match z with
      | inl k => Visit B d k u (B.orient u k).1 (B.orient u k).2
      | inr v => Encounter B d u v := by
  obtain ⟨r,l,g,hit,q⟩ := interval_pick h
  have win := idx.slide fr s w q
  obtain ⟨i,rank,e⟩ := idx.all g
  rw [Board.slot,e] at hit
  by_cases hi : i ∈ B.assigned
  · simp only [if_pos hi] at hit
    cases row : B.row d axis D i with
    | none => simp [row] at hit
    | some y =>
      rw [row] at hit
      cases Option.some.inj hit
      subst r
      cases z <;> exact ⟨l,win,idx.row_spec fr win hi row⟩
  simp [hi] at hit

end Indexed
end FastLDMI.HI
